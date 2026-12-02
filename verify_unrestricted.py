"""Replay the mathematical proof record for all finite d-ary hosts."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RUN = ROOT / "runs/dary"
EXPECTED = "0c0cff874213ae32c5f6d827b18b3248b24bf991"
REVIEWERS = ("U3one", "U3two", "U3three")


def run(*args, cwd=ROOT):
    subprocess.run([sys.executable, *map(str, args)], cwd=cwd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also recompute all current-window guarded inputs and key inherited certificates")
    parser.add_argument("--independent", action="store_true",
                        help="also run the independently written full-domain scanners")
    options = parser.parse_args()
    workdir = str(ROOT)
    subprocess.run(["git", "-C", workdir, "merge-base", "--is-ancestor", EXPECTED, "HEAD"], check=True)
    anchors = subprocess.check_output(["git", "-C", workdir, "ls-tree", "-r", "-z", EXPECTED,
                                      "--", "runs/dary", "sources/paper.pdf"])
    checked_files = 0
    for entry in anchors.split(b"\0"):
        if not entry:
            continue
        description, name = entry.split(b"\t", 1)
        relative = name.decode()
        if relative == "runs/dary/ledger.json":
            continue  # live state accrues new evidence; the previous ledger remains in Git
        metadata = description.split()
        if metadata[1] != b"blob":
            raise ValueError("non-blob frozen artifact: " + relative)
        contents = (ROOT / relative).read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(contents)).encode() + b"\0" + contents).hexdigest()
        if digest.encode() != metadata[2]:
            raise ValueError("frozen artifact changed: " + relative)
        checked_files += 1
    print(f"Frozen mathematical submission matched on {checked_files} files", flush=True)
    for reviewer in REVIEWERS:
        run("check_resolution.py", RUN, reviewer)
    for reviewer in ("F2", "F3", "L2", "F2large", "V3outer"):
        run("replay_verdict.py", RUN, reviewer)
    run("-m", "unittest", "discover", "-s", "tests")
    if options.full:
        run(RUN / "W3/recovery/replay-unrestricted.py", ROOT)
        run(RUN / "W3/recovery/replay-adjacent.py", ROOT)
        run(RUN / "recovery/replay-final.py")
        run(RUN / "baseblock/direct_replay.py")
    if options.independent:
        for reviewer, names in {
            "U3one": ("check_v1.py", "base_v1.py", "subsets-v1.py"),
            "U3two": ("recompute_v1.py",),
            "U3three": ("full-scan-v1.py", "inherited-scan-v1.py", "zoom-v1.py"),
        }.items():
            for name in names:
                run(RUN / "reviews" / reviewer / name)
    print("All requested mathematical evidence checks passed.", flush=True)


if __name__ == "__main__":
    main()
