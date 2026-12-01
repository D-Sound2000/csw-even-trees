#!/usr/bin/env python3
"""Compile serial generated certificate parts into the same Dary package as the mathematical dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    src, out = args.source.resolve(), args.output.resolve()
    if not (out / "Dary" / "Profile.olean").is_file():
        parser.error("First compile Dary.Profile into the designated output")
    names = (src / "module-order.txt").read_text().splitlines()
    if len(set(names)) != len(names):
        parser.error("Duplicate module")
    receipt = json.loads(args.receipt.read_text()) if args.resume and args.receipt.exists() else {}
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["DARY_DEPENDENCY_PATH"])
    modules = set(names)
    built = {}
    for name in names:
        rel = Path(*name.split("."))
        source = src / rel.with_suffix(".lean")
        obj = out / rel.with_suffix(".olean")
        code = source.read_bytes()
        imports = [line[7:].strip() for line in code.decode().splitlines() if line.startswith("import ")]
        chain = hashlib.sha256(code)
        for dep in imports:
            if dep in modules:
                chain.update(built[dep].encode())
            elif dep.startswith("Dary."):
                chain.update((out / Path(*dep.split(".")).with_suffix(".olean")).read_bytes())
        digest = chain.hexdigest()
        if not (args.resume and receipt.get(name) == digest and obj.is_file()):
            print("Checking", name, flush=True)
            subprocess.run([args.lean, "--threads=1", "--root=" + str(src), "-o", str(obj), str(source)], env=env, check=True)
            receipt[name] = digest
            tmp = args.receipt.with_suffix(".tmp")
            tmp.write_text(json.dumps(receipt, indent=2) + "\n")
            tmp.replace(args.receipt)
        built[name] = digest


if __name__ == "__main__":
    main()
