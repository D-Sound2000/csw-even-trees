"""Elaborate the fixed statement and enforce a transitive axiom whitelist."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ACCEPTED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=["Scope", "Cofinite", "Unrestricted"])
    parser.add_argument("--lake", action="store_true")
    args = parser.parse_args()
    source = ROOT / "audit" / (args.scope + ".lean")
    expected = re.findall(r"^#print axioms ([\w.]+)$", source.read_text(), re.MULTILINE)
    command = ["lake", "env", "lean"] if args.lake else [os.environ.get("DARY_LEAN", "lean")]
    run = subprocess.run(command + ["--trust=0", str(source)], cwd=ROOT, capture_output=True, text=True)
    output = run.stdout + run.stderr
    sys.stdout.write(output)
    if run.returncode or not expected or "uses 'sorry'" in output:
        return 1
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    found = {}
    for name, axioms in re.findall(pattern, output):
        if name in found:
            return 1
        found[name] = {word.strip() for word in axioms.split(",") if word.strip()}
    if set(found) != set(expected):
        print("Missing or unexpected transitive axiom reports.", file=sys.stderr)
        return 1
    for name, axioms in found.items():
        extra = axioms - ACCEPTED
        if extra:
            print(f"{name} depends on unapproved axioms {sorted(extra)}", file=sys.stderr)
            return 1
    print(f"Accepted {len(expected)} transitive kernel axiom reports for {args.scope}.")
    if args.scope == "Unrestricted":
        required = [
            "Dary.BinaryInput.binary_extremality",
            "Dary.SparseTP.residual",
            "Dary.CertFiniteOrder.normalized_choices",
            "Dary.CertFiniteOrder.low_cells",
            "Dary.CertLow.Room.all_rooms",
            "Dary.CertThird.bounded_third",
            "Dary.Root.Coverage.ternary_base_verified",
            "Dary.Root.Coverage.ternary_low_verified",
            "Dary.Root.Coverage.tail_verified",
        ]
        prefix = subprocess.check_output(command + ["--print-prefix"], cwd=ROOT, text=True).strip()
        return subprocess.run(command + [
            "--trust=0", "--run", str(ROOT / "audit/KernelDependencies.lean"),
            "Dary", "Dary.finite_even_tree_extremality", *required,
        ], cwd=ROOT, env=dict(os.environ, LEAN_SYSROOT=prefix)).returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
