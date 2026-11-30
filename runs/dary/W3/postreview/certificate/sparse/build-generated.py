#!/usr/bin/env python3
"""Compile the generated arithmetic evidence serially in a clean output directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


def run(command, cwd, env, timeout):
    process = subprocess.Popen(
        command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        start_new_session=True, text=True, encoding="utf-8", errors="replace",
    )
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        raise RuntimeError(f"Wall-time limit reached for {command[-1]}\n{output[-4000:]}")
    if process.returncode:
        raise RuntimeError(f"Command exited {process.returncode} for {command[-1]}\n{output[-4000:]}")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("outputs", type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--dependency-path", required=True,
                        help="Prebuilt project and pinned Mathlib olean directories joined by the platform path separator")
    parser.add_argument("--seconds", default=120, type=int)
    parser.add_argument("--memory-mb", default=1536, type=int)
    args = parser.parse_args()
    if args.seconds < 1 or args.memory_mb < 1:
        parser.error("Resource limits must be positive")
    src, out, lean = args.generated.resolve(), args.outputs.resolve(), args.lean.resolve()
    if src == out:
        parser.error("Use a separate output directory")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if not re.search(r"version 4\.19\.0\b", version, re.I):
        raise RuntimeError(f"Unexpected Lean version: {version}")
    help_text = subprocess.check_output([str(lean), "--help"], text=True)
    if "--memory" not in help_text:
        raise RuntimeError("This binary does not advertise its memory-limit flag")
    flags = [f"--memory={args.memory_mb}"]
    if "--threads" in help_text:
        flags.append("--threads=1")
    modules = (src / "module-order.txt").read_text().splitlines()
    if not modules or len(modules) != len(set(modules)):
        raise RuntimeError("Empty or repeated module in manifest")
    out.mkdir()
    (out / "logs").mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out) + os.pathsep + args.dependency_path
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audit_names = ["Dary.SparseTP.residual"]
    completed, imports = set(), set()
    receipt = {"scope": "Generated arithmetic only", "lean": version, "module_results": []}
    for name in modules:
        if not re.fullmatch(r"Dary\.[A-Za-z][A-Za-z0-9]*", name):
            raise RuntimeError(f"Invalid generated module name: {name}")
        path = Path(*name.split("."))
        source = src / path.with_suffix(".lean")
        data = source.read_bytes()
        body = data.decode()
        for dep in re.findall(r"^import (\S+)$", body, re.M):
            if dep in modules and dep not in completed:
                raise RuntimeError(f"Unbuilt dependency {dep} for {name}")
        target = out / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        log = run([str(lean), *flags, f"--root={src}", "-o", str(target), str(source)],
                  src, env, args.seconds)
        (out / "logs" / f"{name}.log").write_text(log)
        if not target.is_file() or "declaration uses 'sorry'" in log:
            raise RuntimeError(f"Incomplete generated module {name}")
        if name.startswith("Dary.SparseEndpoints"):
            imports.add(name)
            audit_names.extend("Dary.Sparse." + e for e in re.findall(r"^theorem (e_\w+)\s*:", body, re.M))
        completed.add(name)
        receipt["module_results"].append({
            "name": name, "source_sha256": hashlib.sha256(data).hexdigest(),
            "elapsed_seconds": round(time.monotonic()-start, 3),
        })
        (out / "partial-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if len(audit_names) != 1536 or len(set(audit_names)) != len(audit_names):
        raise RuntimeError("Missing or repeated arithmetic axiom audit target")
    audit_source = out / "AuditGenerated.lean"
    audit_source.write_text("\n".join(
        [f"import {name}" for name in sorted(imports | {"Dary.SparseTP"})] +
        [f"#print axioms {name}" for name in audit_names]) + "\n")
    output = run([str(lean), *flags, f"--root={out}", str(audit_source)], out, env, args.seconds)
    (out / "axioms.txt").write_text(output)
    audited = {name: set() for name in re.findall(r"'([^']+)' does not depend on any axioms", output)}
    for name, items in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.S):
        audited[name] = {item.strip() for item in items.split(",") if item.strip()}
    if set(audit_names) != set(audited):
        raise RuntimeError("Missing or unexpected axiom report entries")
    unexpected = {name: sorted(values-allowed) for name, values in audited.items() if values-allowed}
    if unexpected:
        raise RuntimeError(f"Unexpected axioms: {unexpected}")
    receipt["audited_theorems"] = len(audited)
    receipt["axioms_seen"] = sorted(set().union(*audited.values()))
    (out / "verified-arithmetic-only.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
