"""Repeat the settled reference investigation without invoking a model or altering its ledger."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from replay_verdict import reproduce, same_json


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def read(path):
    return json.loads((HERE / path).read_bytes())


def experiment(program, data):
    job = subprocess.run(
        [sys.executable, str(ROOT / "execute.py"), str(HERE / program), "--seconds", "25", "--steps", "2000000"],
        input=json.dumps(data), text=True, capture_output=True, timeout=30,
    )
    check(job.returncode == 0, job.stderr)
    return json.loads(job.stdout)


def main():
    result = experiment("search/discover.py", read("search/input.json"))
    check(same_json(result, read("search/output.json")), "Discovery output changed")
    check(same_json(result, read("v1/candidate.json")), "Verifier did not receive the discovery witness")
    tiny = experiment("search/tiny.py", read("search/tiny-input.json"))
    check(tiny == {"targets_checked": 730, "representable": 10, "mismatches": 0}, "Tiny oracle mismatch")
    positive, negative = reproduce(HERE, "v1"), reproduce(HERE, "v2")
    check(positive["verdict"] == "accept" and negative["verdict"] == "reject", "Verdict mismatch")
    # Independent reference arithmetic runs directly in the host standard library.
    # No worker program is imported or executed by the host.
    check(sum(pow(x, 5) for x in result["bases"]) == 144**5 == 61917364224, "Reference sum mismatch")
    check(3**3 + 4**3 + 5**3 == 6**3 == 216, "Negative-control equality changed")
    for control in read("v1/controls.json"):
        actual = experiment("v1/check.py", control["input"])
        check(same_json(actual, control["output"]), "Verifier 1 control changed")
    for prefix in ["control", "equality-control"]:
        actual = experiment("v2/check.py", read(f"v2/{prefix}.json"))
        check(same_json(actual, read(f"v2/{prefix}-output.json")), "Verifier 2 control changed")
    # This exact equality satisfies the count condition, but its zero is inadmissible.
    zero = {"exponent": 5, "bases": [0, 7], "rhs": 7}
    for checker in ["v1/check.py", "v2/check.py"]:
        check(experiment(checker, zero)["verdict"] == "reject", "Zero-base control failed")
    state = read("ledger.json")
    check(state["outcome"] == "verified" and state["novelty"] == "prior-result-found", "Benchmark classification changed")
    for v in ["v1", "v2"]:
        events = state["events"]
        frozen = next(e["sequence"] for e in events if e["kind"] == "formalization-frozen" and e["actor"] == v)
        presented = next(e["sequence"] for e in events if e["kind"] == "candidate-presented" and e["verifier"] == v)
        check(frozen < presented, "Candidate disclosed before freeze")
    for path in (HERE / "objects").iterdir():
        check(hashlib.sha256(path.read_bytes()).hexdigest() == path.name, f"Damaged evidence: {path.name}")
    print("PASS: reduced search, 730 tiny targets, two sealed verifier replays, "
          "adversarial controls, native arithmetic, handoff order and evidence hashes.")


if __name__ == "__main__":
    main()
