"""Compile the checked dependency closure in a new output directory.

The caller supplies clean Git checkouts of this project and the pinned binary
proof, Lean 4.19.0, and the pinned mathlib dependency path. Only mathematics
dependencies may come from the external cache.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from proof_sources import scan_project

FORMAL = Path(__file__).resolve().parents[1]
BINARY_REV = "8734ea5f952845dd9e5f48aa14e6ea2bdeb9933e"


def git(checkout, *arguments):
    return subprocess.check_output(["git", "-C", checkout, *arguments], text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=["Scope", "Cofinite", "Unrestricted"])
    parser.add_argument("--csw", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    csw = args.csw.resolve()
    output = args.out.resolve()
    if git(csw, "rev-parse", "HEAD") != BINARY_REV:
        parser.error("incorrect binary proof revision")
    for project in (FORMAL, csw):
        if git(project, "status", "--porcelain", "--untracked-files=all"):
            parser.error(f"checkout is dirty: {project}")
    lean = os.environ.get("DARY_LEAN", "lean")
    dependencies = os.environ["DARY_DEPENDENCY_PATH"].split(os.pathsep)
    for path in dependencies:
        if any((Path(path) / module).exists() for module in ["CSW", "CSW.olean", "Dary", "Dary.olean"]):
            parser.error("external cache contains a project module")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.19\.0\b", version):
        parser.error(f"incorrect Lean version: {version}")
    print(version, flush=True)
    print("d-ary revision", git(FORMAL, "rev-parse", "HEAD"), flush=True)
    print("binary revision", BINARY_REV, flush=True)
    output.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output)] + dependencies))
    print("Scanned", scan_project(FORMAL, "Dary"), "static d-ary sources and",
          scan_project(csw, "CSW"), "binary sources for prohibited proof tokens.", flush=True)
    done = set()
    generated = output / "generated"

    def generated_source(relative):
        if not generated.exists():
            record = json.loads((FORMAL / "certificates" / "reproduction.json").read_text())
            for path, digest in record["inputs"].items():
                actual = hashlib.sha256((FORMAL.parent / path).read_bytes()).hexdigest()
                if actual != digest:
                    raise ValueError(f"Archived certificate input hash mismatch: {path}")
            subprocess.run(
                [sys.executable, "-B", str(FORMAL / "certificates" / "materialize.py"), str(generated)],
                cwd=FORMAL, env=env, check=True,
            )
            print("Scanned", scan_project(generated, "Dary"), "generated proof sources.", flush=True)
            manifest = (generated / "sources.json").read_bytes()
            if hashlib.sha256(manifest).hexdigest() != record["source_manifest_sha256"]:
                raise ValueError("Materialized certificate source manifest differs from the archived hash")
            if len(json.loads(manifest)) != record["module_count"]:
                raise ValueError("Materialized certificate source count differs from the archived count")
        return generated / relative.with_suffix(".lean")

    def imports(source):
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                for word in line.split()[1:]:
                    if re.fullmatch(r"(?:CSW|Dary)(?:\.[A-Za-z0-9_]+)*", word):
                        yield word

    def build(name):
        if name in done:
            return
        relative = Path(*name.split("."))
        root = csw if name.split(".")[0] == "CSW" else FORMAL
        source = root / relative.with_suffix(".lean")
        if name.startswith("Dary.") and not source.is_file():
            source = generated_source(relative)
            root = generated
        for dependency in imports(source):
            build(dependency)
        target = output / relative.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print("Checking", name, flush=True)
        subprocess.run([lean, "-o", str(target), str(source)], env=env, cwd=root, check=True)
        done.add(name)

    for module in imports(FORMAL / "audit" / (args.scope + ".lean")):
        build(module)
    subprocess.run([sys.executable, str(FORMAL / "audit" / "check.py"), args.scope], env=env, check=True)
    print(f"Checked {len(done)} project modules from source.", flush=True)


if __name__ == "__main__":
    main()
