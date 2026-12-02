"""Check a verifier's explicit full-target sign-off before closing a research run."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from replay_verdict import reproduce


def read_object(run, ref):
    digest = ref["sha256"]
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("Invalid evidence digest")
    data = (run / "objects" / digest).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Evidence changed: {ref['path']}")
    return data


def check(run, verifier):
    state = json.loads((run / "ledger.json").read_bytes())
    target = state["interpretation"]
    read_object(run, target)
    review = state["verifiers"][verifier]
    if review["stage"] != "complete" or review["verdict"] != "accept":
        raise ValueError("The selected review must be complete and accepted")
    candidate = review["candidate"]
    read_object(run, candidate)
    read_object(run, review["interpretation"])
    manifest = json.loads(read_object(run, review["manifest"]))
    if manifest.get("resolves_interpretation_sha256") != target["sha256"]:
        raise ValueError("Full-target scope was not attested for the approved interpretation")
    if manifest.get("resolving_candidate_sha256") != candidate["sha256"]:
        raise ValueError("Full-target attestation differs from the presented candidate")
    if manifest.get("verdict") != "accept" or manifest.get("kind") != review["kind"]:
        raise ValueError("Manifest and ledger verdict or claim kind disagree")
    for other in state["verifiers"].values():
        if other.get("candidate", {}).get("sha256") == candidate["sha256"]:
            if other["stage"] != "complete" or other.get("verdict") != "accept":
                raise ValueError("An unresolved or adverse review exists for this candidate")
    for name, ref in review["evidence"].items():
        if manifest.get(name) != ref["path"]:
            raise ValueError(f"The sealed manifest identifies different evidence for {name}")
        read_object(run, ref)
    if manifest["computational"]:
        reproduce(run, verifier)
    return {"target": state["target"], "verifier": verifier, "kind": review["kind"],
            "interpretation_sha256": target["sha256"], "candidate_sha256": candidate["sha256"],
            "manifest_sha256": review["manifest"]["sha256"], "computational_replay": manifest["computational"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("verifier")
    args = parser.parse_args()
    try:
        print(json.dumps(check(args.run, args.verifier), indent=2))
    except (OSError, KeyError, ValueError) as exc:
        parser.exit(1, f"Resolution check failed: {exc}\n")
