"""Reproduce a computational verdict from content-addressed evidence, offline."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def same_json(left, right):
    # Comparing parsed Python objects directly would treat JSON true as 1.
    return json.dumps(left, sort_keys=True, allow_nan=False) == json.dumps(right, sort_keys=True, allow_nan=False)


def reproduce(run, verifier):
    state = json.loads((run / "ledger.json").read_bytes())
    review = state["verifiers"][verifier]
    if review["stage"] != "complete":
        raise ValueError("Verification is incomplete")

    def object_path(ref):
        digest = ref["sha256"]
        if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            raise ValueError("Invalid SHA-256 reference")
        path = run / "objects" / digest
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Content differs from archive record: {ref['path']}")
        return path

    manifest = json.loads(object_path(review["manifest"]).read_bytes())
    if not manifest["computational"]:
        raise ValueError("This review contains a mathematical argument without a computational replay")
    refs = review["evidence"]
    for ref in [review["candidate"], review["interpretation"], *refs.values()]:
        object_path(ref)
    checker = object_path(refs["checker"])
    data = object_path(refs.get("input", review["candidate"]))
    expected = json.loads(object_path(refs["reproduction"]).read_bytes())
    result = subprocess.run(
        [sys.executable, str(ROOT / "execute.py"), str(checker), "--seconds", "60", "--steps", "2000000"],
        input=data.read_bytes(), capture_output=True, timeout=65,
    )
    if result.returncode:
        raise ValueError(result.stderr.decode().strip())
    output = json.loads(result.stdout)
    if not same_json(output, expected):
        raise ValueError("Rerun output differs from the recorded independent output")
    if isinstance(output, dict) and "verdict" in output and output["verdict"] != review["verdict"]:
        raise ValueError("Checker verdict conflicts with the ledger verdict")
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("verifier")
    args = parser.parse_args()
    try:
        print(json.dumps(reproduce(args.run, args.verifier), sort_keys=True))
    except (KeyError, ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Replay failed: {error}\n")
