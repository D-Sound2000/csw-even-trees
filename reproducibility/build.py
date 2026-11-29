#!/usr/bin/env python3
"""Recompile CSW and each needed third-party module in an empty output directory."""
import argparse
import concurrent.futures
import datetime
import graphlib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
RELEASE = "4.19.0"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def resolve_module(root, module, suffix):
    return root.joinpath(*module.split(".")).with_suffix(suffix)


def run(cmd, cwd, env):
    return subprocess.run(cmd, cwd=cwd, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)


def build(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    logdir = out / "logs"
    objects = out / "lib"
    for path in (logdir, objects, out / "home", out / "tmp"):
        path.mkdir()
    project = args.project.resolve()
    lean = Path(shutil.which(args.lean) or args.lean).resolve()
    env = {"HOME": str(out / "home"), "PATH": str(lean.parent) + os.pathsep + os.defpath,
           "TMPDIR": str(out / "tmp"), "LEAN_PATH": str(objects), "LC_ALL": "C"}
    version = run([lean, "--version"], project, env)
    short_version = run([lean, "--short-version"], project, env)
    if short_version.stdout.strip() != RELEASE or short_version.returncode:
        raise ValueError(f"Expected Lean {RELEASE}, got {short_version.stdout}")
    core_library = Path(run([lean, "--print-libdir"], project, env).stdout.strip()).resolve()
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v" + RELEASE:
        raise ValueError("Unexpected lean-toolchain pin")
    info = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "compiler_version": version.stdout.strip(), "compiler_sha256": digest(lean),
            "compiler_path": str(lean), "standard_library": str(core_library),
            "new_object_directory": str(objects), "jobs": args.jobs,
            "python": sys.version, "project": str(project), "core_only": args.core,
            "modules": {}, "result": "incomplete"}
    write_json(out / "build.json", info)
    try:
        roots = {"CSW": project}
        if not args.core:
            from vendor import extract_checked
            vendor = extract_checked(args.vendor, out / "vendor", project, HERE / "vendor-lock.json")
            for entry in vendor.iterdir():
                if entry.is_dir() and entry.name.isidentifier():
                    roots[entry.name] = vendor
        for ns in roots:
            (objects / ns).mkdir()
        if args.core:
            targets = ["CSW.Theorem"]
        else:
            targets = ["CSW"] + sorted(".".join(p.relative_to(project).with_suffix("").parts)
                                       for p in (project / "CSW").rglob("*.lean"))
        info["targets"] = targets
        graph = {}
        modules = {}
        pending = set(targets)
        while pending:
            module = pending.pop()
            if module in graph:
                continue
            root = roots[module.split(".")[0]]
            source = resolve_module(root, module, ".lean")
            result = run([lean, "--deps", str(source.relative_to(root))], root, env)
            if result.returncode:
                (logdir / (module + ".deps.log")).write_text(result.stdout)
                raise RuntimeError(f"Lean import scan failed for {module}: {result.stdout}")
            local = set()
            for line in result.stdout.splitlines():
                path = Path(line).resolve()
                if path.is_relative_to(core_library) and path.is_file():
                    continue
                if not path.is_relative_to(objects) or path.suffix != ".olean":
                    raise RuntimeError(f"Unexpected import for {module}: {path}")
                local.add(".".join(path.relative_to(objects).with_suffix("").parts))
            graph[module] = local
            modules[module] = (root, source)
            pending.update(local - graph.keys())
        info["source_sha256"] = {m: digest(s) for m, (_, s) in modules.items()}
        info["imports_outside_toolchain"] = {m: sorted(ds) for m, ds in graph.items()}
        ordered = graphlib.TopologicalSorter(graph)
        ordered.prepare()

        def compile_module(module):
            root, source = modules[module]
            dest = resolve_module(objects, module, ".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            flags = ["-j1", "-s40000"]
            if module.split(".")[0] == "Mathlib":
                flags += ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]
            if module.startswith("CSW"):
                flags += ["-DwarningAsError=true"]
            cmd = [lean, *flags, "-o", str(dest), str(source.relative_to(root))]
            started = time.monotonic()
            proc = run(cmd, root, env)
            (logdir / (module + ".log")).write_text(proc.stdout)
            return {"exit": proc.returncode, "seconds": round(time.monotonic() - started, 3),
                    "olean_sha256": digest(dest) if proc.returncode == 0 else None,
                    "command": list(map(str, cmd)), "working_directory": str(root)}

        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            running = {}
            while ordered.is_active():
                for m in ordered.get_ready():
                    running[pool.submit(compile_module, m)] = m
                done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
                for job in done:
                    m = running.pop(job)
                    record = job.result()
                    info["modules"][m] = record
                    if record["exit"]:
                        for queued in running:
                            queued.cancel()
                        raise RuntimeError(f"Compilation failed for {m}; see {logdir / (m + '.log')}")
                    ordered.done(m)
                    if m.startswith("CSW") or len(info["modules"]) % 100 == 0:
                        print(f"{len(info['modules'])}/{len(graph)} {m}", flush=True)
        info["result"] = "success"
    except BaseException as error:
        info["error"] = str(error)
        raise
    finally:
        write_json(out / "build.json", info)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path, help="formally pinned project root")
    parser.add_argument("--out", required=True, type=Path, help="new, nonexistent output directory")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--core", action="store_true", help="rebuild the main theorem from Lean core only")
    parser.add_argument("--vendor", type=Path, default=HERE / "upstream-sources.tar.gz")
    parser.add_argument("--jobs", type=int, default=4)
    build(parser.parse_args())
