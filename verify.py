#!/usr/bin/env python3
"""Build the frozen CSW project in a new directory and audit its theorem dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

PROJECT = Path(__file__).resolve().parent
TARGETS = [
    "CSW.finite_even_tree_extremality",
    "CSW.balanced_extremality",
    "CSW.MathlibInterface.successfulLeafSets_card_le",
    "CSW.MathlibInterface.finiteHostMaximum",
]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 release executable")
    parser.add_argument("--out", type=Path, required=True, help="a new directory for results")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    out = args.out.resolve()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("Provide the Lean 4.19.0 executable with --lean")
    builder = PROJECT / "reproducibility/build.py"
    subprocess.run([sys.executable, str(builder), "--project", str(PROJECT), "--out",
                    str(out), "--lean", lean, "--jobs", str(args.jobs)], check=True)
    env = {"HOME": str(out / "home"), "TMPDIR": str(out / "tmp"),
           "PATH": str(Path(lean).parent) + os.pathsep + os.defpath,
           "LEAN_PATH": str(out / "lib"), "LEAN_ABORT_ON_PANIC": "1", "LC_ALL": "C"}
    commands = {
        "source-interpretation": ["--trust=0", "audit/SourceInterpretation.lean"],
        "finite-set-interpretation": ["--trust=0", "audit/FinsetRepresentation.lean"],
        "kernel-replay": ["--trust=0", "audit/KernelReplay.lean"],
    }
    records = {}
    for label, options in commands.items():
        proc = subprocess.run([lean, *options], env=env, cwd=PROJECT, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, check=False)
        log = out / "logs" / (label + ".log")
        log.write_bytes(proc.stdout)
        if proc.returncode:
            sys.exit(f"{label} failed with status {proc.returncode}. See {log}")
        record = {"exit": proc.returncode, "log_sha256": hashlib.sha256(proc.stdout).hexdigest()}
        records[label] = record
        print(f"{label} passed", flush=True)
    control_dir = out / "independent-audit"
    subprocess.run([sys.executable, str(PROJECT / "reproducibility/audit.py"),
                    "--build", str(out), "--project", str(PROJECT), "--lean", lean,
                    "--out", str(control_dir)], cwd=PROJECT, check=True)
    control_receipt = control_dir / "audit.json"
    controls = json.loads(control_receipt.read_text())
    if controls["status"] != "pass":
        sys.exit(f"Independent trust audit failed. See {control_receipt}")
    records["independent-trust-and-negative-controls"] = {
        "exit": 0, "receipt_sha256": hashlib.sha256(control_receipt.read_bytes()).hexdigest()}
    receipt = {"result": "success", "theorems": TARGETS, "checks": records}
    (out / "audit.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Verification passed. Compiler and audit receipts are in {out}", flush=True)

if __name__ == "__main__":
    main()
