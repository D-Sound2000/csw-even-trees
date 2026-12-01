#!/usr/bin/env python3
"""Materialize each generated Lean source into a fresh build-only directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


SCRIPTS = Path(__file__).resolve().parent
REPO = SCRIPTS.parents[1]
ARCHIVE = REPO / "runs/dary/W3/postreview/certificate"


def generate(destination):
    destination.mkdir(parents=True, exist_ok=False)
    output = destination / "Dary"
    output.mkdir()
    manifest = {}
    with tempfile.TemporaryDirectory(prefix="dary-formal-inputs-", dir=destination) as tmp:
        tmp = Path(tmp)
        sparse = tmp / "sparse"
        low = tmp / "low"
        normal = tmp / "normal"
        edges = tmp / "edges"
        clipped = tmp / "clipped"
        third = tmp / "third"
        rooms = tmp / "rooms"
        ternary_seeds = tmp / "ternary-seeds"
        ternary_compact = tmp / "ternary-compact"
        ternary_small = tmp / "ternary-small"
        fixture = ARCHIVE / "sparse/fixtures.json"
        commands = [
            ["node", ARCHIVE / "sparse/split-modules.cjs", fixture, sparse],
            [sys.executable, SCRIPTS / "prepare_sparse.py", sparse],
            [sys.executable, SCRIPTS / "make_corners.py", fixture, normal],
            [sys.executable, SCRIPTS / "make_low.py", ARCHIVE / "root/low-certificates.json", sparse, low],
            [sys.executable, SCRIPTS / "make_low_room.py", sparse, low, rooms],
            [sys.executable, SCRIPTS / "make_edges.py", sparse, low, edges],
            [sys.executable, SCRIPTS / "make_clipped.py", normal, low, clipped],
            [sys.executable, SCRIPTS / "make_third.py", third],
            [sys.executable, SCRIPTS / "make_ternary_seeds.py", ternary_seeds],
            [sys.executable, SCRIPTS / "make_ternary_compact.py", sparse, ternary_compact],
            [sys.executable, SCRIPTS / "make_ternary_small.py", sparse, ternary_small],
        ]
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        for command in commands:
            subprocess.run(command, env=env, check=True)
        for folder in [sparse,normal,low,edges,clipped,third,rooms,ternary_seeds,ternary_compact,ternary_small]:
            for old in sorted((folder/"Dary").glob("*.lean")):
                new = output / old.name
                if new.exists() or (SCRIPTS.parent / "Dary" / old.name).exists():
                    raise ValueError(f"Duplicate static or generated module name {old.name}")
                manifest["Dary."+old.stem] = hashlib.sha256(old.read_bytes()).hexdigest()
                old.replace(new)
    (destination / "sources.json").write_text(json.dumps(manifest, indent=2, sort_keys=True)+"\n")
    print(f"Materialized {len(manifest)} unique Lean source modules. No kernel compilation was performed.")
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    generate(args.destination.resolve())


if __name__ == "__main__":
    main()
