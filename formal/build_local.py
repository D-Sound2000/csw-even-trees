"""Compile local Lean modules in dependency order using an installed or prebuilt environment."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", default=["Dary"])
    parser.add_argument("--out", type=Path, default=Path(".build"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    out = args.out.resolve()
    lean = os.environ.get("DARY_LEAN") or shutil.which("lean")
    if not lean:
        parser.error("Lean 4.19.0 must be available on PATH or via DARY_LEAN")
    extra_path = os.environ.get("DARY_DEPENDENCY_PATH") or os.environ.get("LEAN_PATH", "")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(out), extra_path])))
    done = set()
    def compile_module(name):
        if name in done:
            return
        if not re.fullmatch(r"Dary(?:\.[A-Za-z0-9_]+)*", name):
            raise ValueError("unknown local Lean module " + name)
        relative = Path(*name.split("."))
        src = root / relative.with_suffix(".lean")
        for line in src.read_text().splitlines():
            for dep in re.findall(r"\bDary(?:\.[A-Za-z0-9_]+)+", line) if line.startswith("import ") else []:
                compile_module(dep)
        target = out / relative.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print("Checking " + name, flush=True)
        subprocess.run([lean, "-o", str(target), str(src)], cwd=root, env=env, check=True)
        done.add(name)
    for module in args.modules:
        compile_module(module)


if __name__ == "__main__":
    main()
