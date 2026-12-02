"""Reproduce the same frozen theorem in two disjoint, clean Git checkouts.

Supply DARY_DEPENDENCY_PATH for the pinned mathlib and its dependencies and
DARY_LEAN for Lean 4.19.0. Only the mathlib dependency path is shared.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


PROJECT = Path(__file__).resolve().parents[2]
CSW_REVISION = "8734ea5f952845dd9e5f48aa14e6ea2bdeb9933e"


def git(*args):
    return subprocess.check_output(["git", *map(str, args)], text=True).strip()


def clone(source, revision, destination):
    git("clone", "-q", "--no-local", "--no-checkout", source, destination)
    git("-C", destination, "checkout", "-q", "--detach", revision)
    head = git("-C", destination, "rev-parse", "HEAD")
    if head != revision:
        raise RuntimeError(f"Expected {revision} but checked out {head}")
    if git("-C", destination, "status", "--porcelain", "--untracked-files=all"):
        raise RuntimeError(f"New checkout is dirty at {destination}")


def now():
    return datetime.now(timezone.utc).isoformat()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csw", required=True, help="The repository containing the pinned binary proof")
    parser.add_argument("--out", required=True, type=Path, help="A new directory")
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--second-dependency-path", help="Use independent mathematics objects for the second build.")
    parser.add_argument("--scope", default="Unrestricted", choices=["Scope", "Cofinite", "Unrestricted"])
    args = parser.parse_args()
    revision = git("-C", PROJECT, "rev-parse", "--verify", args.revision + "^{commit}")
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=False)
    lean = os.environ.get("DARY_LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", LEAN_ABORT_ON_PANIC="1")
    for label in ["first", "second"]:
        checkout = output / label
        checkout.mkdir()
        dary = checkout / "dary"
        csw = checkout / "csw"
        clone(PROJECT, revision, dary)
        clone(args.csw, CSW_REVISION, csw)
        log = checkout / "verification.log"
        start = now()
        command = [sys.executable, "-B", str(dary / "formal/audit/clean_build.py"), args.scope,
                   "--csw", str(csw), "--out", str(checkout / "build")]
        print(f"{label} checkout at {revision}, log {log}", flush=True)
        local_env = env.copy()
        if label == "second" and args.second_dependency_path:
            local_env["DARY_DEPENDENCY_PATH"] = args.second_dependency_path
        with log.open("w") as f:
            run = subprocess.run(command, stdout=f, stderr=subprocess.STDOUT, env=local_env)
        dirty = git("-C", dary, "status", "--porcelain", "--untracked-files=all")
        dirty_csw = git("-C", csw, "status", "--porcelain", "--untracked-files=all")
        record = dict(scope=args.scope, dary_revision=revision, csw_revision=CSW_REVISION,
                      compiler=version, dependency_path=local_env["DARY_DEPENDENCY_PATH"],
                      started=start, finished=now(), exit=run.returncode,
                      source_clean=not (dirty or dirty_csw),
                      log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
        (checkout / "receipt.json").write_text(json.dumps(record, indent=2) + "\n")
        if run.returncode or not record["source_clean"]:
            raise SystemExit(f"{label} verification failed, see {log}")


if __name__ == "__main__":
    main()
