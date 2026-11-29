"""Durable, single-coordinator research ledger. Run python3 ledger.py --help."""
import argparse
import copy
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import tempfile
import time


AXES = {
    "novelty": ("unchecked", "search-incomplete", "prior-result-found", "no-prior-result-located"),
    "human_review": ("pending", "changes-requested", "approved"),
    "external_validation": ("none", "requested", "endorsed", "challenged"),
}
OUTCOMES = ("verified", "partial", "failed", "inconclusive")
KINDS = ("finite-counterexample", "general-proof", "exhaustive-proof")


class Refused(ValueError):
    """A transition or evidence packet failed validation."""


def require(condition, message):
    if not condition:
        raise Refused(message)


def sync_dir(path):
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic_write(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(data)
            tmp.flush()
            os.fsync(tmp.fileno())
            tmp.close()
            os.replace(tmp.name, path)
            sync_dir(path.parent)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def evidence(root, filename):
    source = (root / filename).resolve()
    require(source.is_relative_to(root) and source.is_file(), f"Expected file in run directory: {filename}")
    relative = source.relative_to(root)
    require(relative.parts[0] not in {"objects", "ledger.json", ".ledger.lock"}, "Provide a named run artifact")
    data = source.read_bytes()
    require(bool(data.strip()), f"Empty evidence: {relative}")
    digest = hashlib.sha256(data).hexdigest()
    objects = root / "objects"
    objects.mkdir(exist_ok=True)
    dest = objects / digest
    if dest.exists():
        require(hashlib.sha256(dest.read_bytes()).hexdigest() == digest, "Damaged evidence object")
    else:
        atomic_write(dest, data)
    return {"path": relative.as_posix(), "sha256": digest}


def event(s, now, actor, kind, **fields):
    s["events"].append({"sequence": len(s["events"]) + 1, "epoch": now, "actor": actor,
                        "kind": kind, **fields})


def charge(s, wall, steady):
    """Account active wall time once, even with parallel jobs or separate CLI processes."""
    if s["phase"] != "active":
        return
    # A backwards wall clock cannot extend a running window on the same boot.
    # If the monotonic clock resets, use elapsed wall time since the last persisted reading.
    elapsed = max(0.0, wall - s["wall_start"], steady - s["steady_start"])
    s["active_seconds"] = min(s["limit_seconds"], s["active_seconds"] + elapsed)
    s["wall_start"], s["steady_start"] = wall, steady
    if s["active_seconds"] >= s["limit_seconds"]:
        s["phase"] = "checkpoint"
        s["report"] = None
        event(s, wall, "ledger", "checkpoint-due", limit_seconds=s["limit_seconds"])
        close_workers(s, wall, "checkpoint")


def close_workers(s, now, reason):
    for worker in s["workers"].values():
        if worker["active"]:
            worker.update(active=False, end_reason=reason, ended=now,
                          ended_at_active_seconds=s["active_seconds"])


def active(s):
    require(s["phase"] == "active", f"Active investigation required; phase={s['phase']}")


def start_window(s, wall, steady):
    s.update(phase="active", wall_start=wall, steady_start=steady,
             window_serial=s.get("window_serial", 0) + 1)


def make_state(a, now):
    require(1 <= a.worker_limit <= 3, "Worker limit must be 1, 2, or 3")
    require(a.initial_minutes in (30, 120), "Use a 30-minute or expressly approved 120-minute initial window")
    s = {"format": 1, "target": a.target, "source": a.source, "phase": "proposed",
         "active_seconds": 0.0, "limit_seconds": 60 * a.initial_minutes, "worker_limit": a.worker_limit,
         "workers": {}, "verifiers": {}, "candidates": {}, "events": [], "approvals": [],
         "correctness": "unassessed", "novelty": "unchecked", "human_review": "pending",
         "external_validation": "none", "outcome": None}
    event(s, now, "coordinator", "target-proposed", target=a.target, source=a.source)
    return s


def research_record(s, root, a, now):
    ref = evidence(root, a.record)
    data = json.loads((root / "objects" / ref["sha256"]).read_bytes())
    require(isinstance(data, dict), "Expected record object")
    require(data.get("kind") in ("attempt", "decision", "contribution", "delegation"), "Unknown record kind")
    statuses = ("planned", "partial", "candidate", "failed", "inconclusive", "verified")
    require(data.get("status") in statuses, "Unknown branch status")
    for key in ("branch", "observation", "action"):
        require(isinstance(data.get(key), str) and data[key].strip(), f"Expected nonempty {key}")
    retrospective = data.get("retrospective", False)
    require(type(retrospective) is bool, "retrospective must be true or false")
    if not retrospective:
        active(s)
    files = data.get("artifacts")
    require(isinstance(files, list) and all(isinstance(f, str) and f.strip() for f in files),
            "artifacts must be a list of file paths in the run directory")
    attachments = [evidence(root, f) for f in files]
    event(s, now, a.actor, "research-record", record_kind=data["kind"], branch=data["branch"],
          observation=data["observation"], action=data["action"], branch_status=data["status"],
          retrospective=retrospective, record=ref, artifacts=attachments)


def verify(s, root, a, now):
    v = s["verifiers"].get(a.verifier, {})
    require(v.get("stage") == "presented", "Freeze interpretation and present candidate first")
    ref = evidence(root, a.evidence)
    data = json.loads((root / "objects" / ref["sha256"]).read_bytes())
    require(isinstance(data, dict), "Expected verification manifest object")
    verdict, kind, computed = data.get("verdict"), data.get("kind"), data.get("computational")
    require(verdict in ("accept", "reject") and kind in KINDS, "Unknown verdict or claim kind")
    require(type(computed) is bool, "Set computational to true or false")
    require(computed or kind == "general-proof", "Finite and exhaustive checks require exact computation")
    names = ["argument", "assumptions", "adversarial"]
    if computed:
        names += ["checker", "reproduction"]
        if "input" in data:
            names.append("input")
    if kind == "exhaustive-proof":
        names += ["coverage"]
    require(all(isinstance(data.get(k), str) for k in names), f"Expected evidence paths: {', '.join(names)}")
    refs = {k: evidence(root, data[k]) for k in names}
    v.update(stage="complete", verdict=verdict, kind=kind, manifest=ref, evidence=refs)
    refresh_correctness(s)
    event(s, now, a.verifier, "verification", verdict=verdict, manifest=ref, evidence=refs)


def refresh_correctness(s):
    # Compare only byte-identical submitted statements or witnesses. A coordinator
    # must identify mathematically equivalent submissions with different encodings.
    groups = {}
    for v in s["verifiers"].values():
        if "candidate" in v:
            digest = v["candidate"]["sha256"]
            groups.setdefault(digest, set()).add(v.get("verdict", "pending"))
    candidates = {}
    for digest, verdicts in groups.items():
        if {"accept", "reject"} <= verdicts:
            candidates[digest] = "disputed"
        elif "accept" in verdicts:
            candidates[digest] = "internally_verified"
        elif "pending" in verdicts:
            candidates[digest] = "candidate"
        else:
            candidates[digest] = "rejected"
    s["candidates"] = candidates
    priority = ("disputed", "internally_verified", "candidate", "rejected")
    s["correctness"] = next((c for c in priority if c in candidates.values()), "unassessed")


def transition(s, root, a, now, steady):
    cmd = a.command
    if cmd == "status":
        return
    if cmd == "guard":
        active(s)
    elif cmd == "approve-target":
        require(s["phase"] == "proposed", "Target already approved")
        interp, approval = evidence(root, a.interpretation), evidence(root, a.approval)
        s["approvals"].append(approval)
        s["interpretation"] = interp
        start_window(s, now, steady)
        event(s, now, "coordinator", "target-approval-recorded", evidence=approval, interpretation=interp)
    elif cmd == "pause":
        active(s)
        s["phase"] = "paused"
        close_workers(s, now, a.reason)
        event(s, now, "coordinator", "paused", reason=a.reason)
    elif cmd == "resume":
        require(s["phase"] == "paused", "Only an explicitly paused run can resume without new approval")
        start_window(s, now, steady)
        event(s, now, "coordinator", "resumed")
    elif cmd == "checkpoint":
        require(s["phase"] == "checkpoint", "No checkpoint due")
        s["report"] = evidence(root, a.report)
        event(s, now, "coordinator", "checkpoint-report", report=s["report"])
    elif cmd == "continue":
        require(s["phase"] == "checkpoint" and s.get("report"), "Record the due checkpoint report first")
        if s["limit_seconds"] == 1800:
            require(a.extend_minutes is None, "First approval releases the remaining 90 minutes")
            limit = 7200
        else:
            require(a.extend_minutes is not None and a.extend_minutes > 0,
                    "Extending the total budget requires --extend-minutes and fresh user approval")
            limit = s["limit_seconds"] + a.extend_minutes * 60
        approval = evidence(root, a.approval)
        require(all(x["sha256"] != approval["sha256"] for x in s["approvals"]), "Supply distinct approval evidence")
        s["approvals"].append(approval)
        s["limit_seconds"] = limit
        start_window(s, now, steady)
        event(s, now, "coordinator", "continuation-approval-recorded", evidence=approval, limit_seconds=limit)
    elif cmd == "delegate":
        active(s)
        require(a.worker not in s["workers"] and a.worker not in s["verifiers"], "Choose a fresh worker ID")
        require(sum(w["active"] for w in s["workers"].values()) < s["worker_limit"], "Worker limit reached")
        instructions = evidence(root, a.instructions)
        s["workers"][a.worker] = {"started": now, "started_at_active_seconds": s["active_seconds"],
                                  "active": True, "instructions": instructions}
        event(s, now, "coordinator", "delegated", worker=a.worker, instructions=instructions)
    elif cmd == "retire":
        active(s)
        w = s["workers"].get(a.worker)
        require(w and w["active"], "Worker not active")
        w.update(active=False, end_reason=a.outcome, ended=now, ended_at_active_seconds=s["active_seconds"])
        event(s, now, "coordinator", "retired", worker=a.worker, outcome=a.outcome)
    elif cmd == "note":
        event(s, now, a.actor, a.kind, text=a.text)
    elif cmd == "record":
        research_record(s, root, a, now)
    elif cmd == "freeze":
        active(s)
        require(a.verifier not in s["workers"] and a.verifier not in s["verifiers"], "Choose a fresh verifier ID")
        ref = evidence(root, a.interpretation)
        s["verifiers"][a.verifier] = {"stage": "frozen", "interpretation": ref}
        event(s, now, a.verifier, "formalization-frozen", interpretation=ref)
    elif cmd == "present":
        active(s)
        v = s["verifiers"].get(a.verifier, {})
        require(v.get("stage") == "frozen", "Fresh verifier must freeze its source interpretation first")
        candidate = evidence(root, a.candidate)
        v.update(stage="presented", candidate=candidate)
        refresh_correctness(s)
        event(s, now, "coordinator", "candidate-presented", verifier=a.verifier, candidate=candidate)
    elif cmd == "verify":
        active(s)
        verify(s, root, a, now)
    elif cmd == "mark":
        require(a.value in AXES[a.axis], f"Allowed for {a.axis}: {', '.join(AXES[a.axis])}")
        ref = evidence(root, a.evidence)
        if a.axis == "human_review" and a.value == "approved":
            require(s["phase"] == "finished" and s["outcome"] == "verified",
                    "Approve the final verified result after the investigation closes")
        scope = [digest for digest, status in s["candidates"].items() if status == "internally_verified"]
        s[a.axis] = a.value
        event(s, now, "coordinator", "assessment", axis=a.axis, value=a.value, evidence=ref,
              verified_candidates=scope)
    elif cmd == "finish":
        require(s["phase"] not in ("proposed", "finished"), "Run must be approved and open")
        require(a.outcome != "verified" or s["correctness"] == "internally_verified",
                "No accepted independent verification")
        close_workers(s, now, a.reason)
        s.update(phase="finished", outcome=a.outcome)
        event(s, now, "coordinator", "finished", outcome=a.outcome, reason=a.reason)


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run_dir", type=Path, help="directory for one target and its evidence")
    actions = p.add_subparsers(dest="command", required=True)
    def command(name, description, *args):
        sub = actions.add_parser(name, help=description, description=description)
        for arg in args:
            sub.add_argument(arg)
        return sub
    init = command("init", "Propose an immutable target", "target", "source")
    init.add_argument("--worker-limit", type=int, default=3)
    init.add_argument("--initial-minutes", type=int, choices=(30, 120), default=30,
                      help="Use 120 only for a phase with explicit advance authorization of two hours")
    command("approve-target", "Record actual user approval and begin clock", "interpretation", "approval")
    command("status", "Show persistent state and remaining budget")
    command("guard", "Fail unless this window permits work")
    command("pause", "Suspend work and clock", "reason")
    command("resume", "Restart explicitly paused window")
    command("checkpoint", "Record progress report at the hard stop", "report")
    cont = command("continue", "Record a distinct user's approval for the next window", "approval")
    cont.add_argument("--extend-minutes", type=int)
    command("delegate", "Reserve a research slot and archive its exact instructions", "worker", "instructions")
    command("retire", "Close a research slot with its outcome", "worker", "outcome")
    command("note", "Append attribution, findings or decisions", "actor", "kind", "text")
    command("record", "Archive structured branch or contribution record and its artifacts", "actor", "record")
    command("freeze", "Seal fresh verifier's source interpretation", "verifier", "interpretation")
    command("present", "Log witness or argument release after freezing", "verifier", "candidate")
    command("verify", "Archive verifier's manifest and referenced evidence", "verifier", "evidence")
    mark = command("mark", "Update an independent assessment axis")
    mark.add_argument("axis", choices=list(AXES))
    mark.add_argument("value")
    mark.add_argument("evidence")
    finish = command("finish", "Record early or budget-limited outcome")
    finish.add_argument("outcome", choices=OUTCOMES)
    finish.add_argument("reason")
    return p


def run(a, clock=None):
    root = a.run_dir.resolve()
    if a.command == "init":
        root.mkdir(parents=True, exist_ok=True)
    require(root.is_dir(), "Unknown run directory")
    with (root / ".ledger.lock").open("a+b") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        now, steady = clock() if clock else (time.time(), time.monotonic())
        path = root / "ledger.json"
        if a.command == "init":
            require(not path.exists(), "Run already initialized")
            state = make_state(a, now)
        else:
            require(path.exists(), "Initialize a run first")
            state = json.loads(path.read_bytes())
            require(state.get("format") == 1, "Unknown ledger format")
            charge(state, now, steady)
            # Preserve an expired window even when the requested action is refused.
            next_state = copy.deepcopy(state)
            try:
                transition(next_state, root, a, now, steady)
            except (ValueError, OSError):
                atomic_write(path, json.dumps(state, indent=2).encode() + b"\n")
                raise
            state = next_state
        atomic_write(path, json.dumps(state, indent=2).encode() + b"\n")
        remaining = max(0, state["limit_seconds"] - state["active_seconds"])
        return dict(state, remaining_seconds=math.floor(remaining),
                    deadline_epoch=(now + remaining if state["phase"] == "active" else None))


def main():
    try:
        state = run(parser().parse_args())
    except (OSError, ValueError) as e:
        print(f"ledger: {e}", file=sys.stderr)
        return 2
    print(json.dumps(state, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
