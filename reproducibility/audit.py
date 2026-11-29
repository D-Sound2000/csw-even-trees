#!/usr/bin/env python3
"""Check exported statements, proof-axiom closure and independent negative controls."""
import argparse
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile

from build import HERE, RELEASE, digest, resolve_module, write_json
from vendor import extract_checked

TARGETS = ["CSW.finite_even_tree_extremality", "CSW.balanced_extremality",
           "CSW.MathlibInterface.successfulLeafSets_card_le", "CSW.MathlibInterface.finiteHostMaximum"]


def audit(build, project, lean, out, archive):
    out.mkdir(parents=True, exist_ok=False)
    for d in ("tmp", "home", "logs", "fixtures"):
        (out / d).mkdir()
    summary = {"checks": {}, "status": "incomplete"}
    objects = build / "lib"
    frozen = json.loads((build / "build.json").read_text())
    if frozen["result"] != "success" or frozen["core_only"]:
        raise ValueError("This audit requires a completed full build")
    if digest(lean) != frozen["compiler_sha256"]:
        raise ValueError("Compiler fingerprint changed after the build")
    env = {"PATH": str(lean.parent) + os.pathsep + os.defpath, "TMPDIR": str(out / "tmp"),
           "HOME": str(out / "home"), "LC_ALL": "C", "LEAN_PATH": str(objects)}
    expected_modules = {p.stem if p.parent == project else "CSW." + p.stem
                        for p in [project / "CSW.lean", *(project / "CSW").glob("*.lean")]}
    for module in expected_modules:
        if frozen["source_sha256"][module] != digest(resolve_module(project, module, ".lean")):
            raise ValueError(f"Changed project source {module}")
    for module, record in frozen["modules"].items():
        if digest(resolve_module(objects, module, ".olean")) != record["olean_sha256"]:
            raise ValueError(f"Changed build output {module}")

    def check(name, args, cwd, expected, includes=(), environment=env):
        proc = subprocess.run([lean, "-j1", "-s40000", *args], cwd=cwd, env=environment,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (out / "logs" / (name + ".log")).write_text(proc.stdout)
        success = ((proc.returncode == 0) == expected
                   and all(s in proc.stdout for s in includes)
                   and not any(s in proc.stdout.lower() for s in ("panic at", "stack overflow")))
        summary["checks"][name] = {"actual_exit": proc.returncode, "expected_to_succeed": expected,
                                    "required_messages": includes, "passed": success}
        write_json(out / "audit.json", summary)
        if not success:
            raise RuntimeError(f"Unexpected result of {name}; see its log")
        print(name + ": pass", flush=True)

    check("expanded-statements", [HERE / "Statement.lean"], project, True)
    check("kernel-axiom-closure", ["--run", HERE / "CheckTrust.lean", "CSW", *TARGETS],
          project, True, ["TRUST CHECK PASSED", *TARGETS])
    controls = [
        ("Valid", "theorem result : 7 + 5 = 12 := rfl", True, "TRUST CHECK PASSED"),
        ("Placeholder", "theorem result : False := by sorry", False, "sorryAx"),
        ("Wrapped", "axiom assumed : False\nopaque wrapped : False := assumed\n"
                    "theorem result : False := wrapped", False, "Wrapped.assumed"),
        ("Native", "theorem result : (4 : Nat) = 2 + 2 := by native_decide", False,
         "Lean.ofReduceBool"),
        ("Unused", "axiom unused : True\ntheorem result : True := True.intro", False,
         "Unused.unused"),
    ]
    for name, source, accepted, marker in controls:
        fixture = out / "fixtures" / name
        fixture.mkdir()
        (fixture / (name + ".lean")).write_text("import Lean\nnamespace " + name + "\n" + source + "\nend " + name + "\n")
        local = {**env, "LEAN_PATH": str(fixture)}
        check(name + "-compile", ["-o", name + ".olean", name + ".lean"], fixture, True, environment=local)
        check(name + "-trust", ["--run", HERE / "CheckTrust.lean", name, name + ".result"], fixture,
              accepted, [marker], local)
        if name == "Placeholder":
            check("placeholder-warnings-fatal", ["-DwarningAsError=true", name + ".lean"],
                  fixture, False, ["sorry"], local)
    fixture = out / "fixtures/Valid"
    check("missing-name", ["--run", HERE / "CheckTrust.lean", "Valid", "Valid.absent"],
          fixture, False, ["missing theorem declaration"], {**env, "LEAN_PATH": str(fixture)})
    (fixture / "WrongType.lean").write_text("import Valid\nexample : False := Valid.result\n")
    check("weakened-statement", ["WrongType.lean"], fixture, False, ["type mismatch"],
          {**env, "LEAN_PATH": str(fixture)})

    # Only this isolated copy changes the (n=4,s=4) entry from 1 to 2.
    seed_fixture = out / "fixtures/certificate"
    (seed_fixture / "CSW").mkdir(parents=True)
    seed = (project / "CSW/SeedData.lean").read_text()
    old = "#[0, 4, 6, 4, 1, 0, 0, 0, 0]"
    if seed.count(old) != 1:
        raise ValueError("The certified input has changed")
    (seed_fixture / "CSW/SeedData.lean").write_text(seed.replace(old, old.replace("4, 1", "4, 2")))
    (seed_fixture / "CSW/Certificate.lean").write_bytes((project / "CSW/Certificate.lean").read_bytes())
    local = {**env, "LEAN_PATH": str(seed_fixture)}
    check("altered-seed-compiles-as-data", ["-o", "CSW/SeedData.olean", "CSW/SeedData.lean"],
          seed_fixture, True, environment=local)
    check("altered-seed-rejected-by-proof", ["CSW/Certificate.lean"], seed_fixture, False,
          ["decide", "false"], local)

    # Re-seal a changed archive so the internal Git-tree check is exercised, too.
    vend = out / "fixtures/vendor"
    vend.mkdir()
    corrupt = vend / "resealed.tar.gz"
    did_change = False
    with tarfile.open(archive) as first, tarfile.open(corrupt, "w:gz") as modified:
        for entry in first:
            data = first.extractfile(entry).read()
            if not did_change and entry.name.endswith(".lean"):
                data += b"\n-- changed after the Git commit\n"
                did_change = True
                entry.size = len(data)
            modified.addfile(entry, io.BytesIO(data))
    if not did_change:
        raise ValueError("No upstream Lean source found")
    resealed = json.loads((HERE / "vendor-lock.json").read_bytes())
    resealed["archive_sha256"] = digest(corrupt)
    lock = vend / "lock.json"
    write_json(lock, resealed)
    try:
        extract_checked(corrupt, vend / "extract", project, lock)
    except ValueError as exc:
        if not str(exc).startswith("Pinned source mismatch"):
            raise
        (out / "logs/resealed-source.log").write_text(str(exc) + "\n")
        summary["checks"]["resealed-source"] = {"passed": True, "diagnostic": str(exc)}
    else:
        raise RuntimeError("Altered archive accepted")
    summary["status"] = "pass"
    summary["release"] = RELEASE
    summary["verified_object_files"] = len(frozen["modules"])
    summary["compiler_sha256"] = digest(lean)
    summary["build_manifest_sha256"] = digest(build / "build.json")
    write_json(out / "audit.json", summary)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "project", "lean", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--vendor", type=Path, default=HERE / "upstream-sources.tar.gz")
    a = p.parse_args()
    audit(a.build.resolve(), a.project.resolve(), a.lean.resolve(), a.out.resolve(), a.vendor.resolve())
