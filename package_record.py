"""Export the committed Git investigation with immediately readable proof materials."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import zipfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    output = args.output.resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    files = ["README.md", "ATTRIBUTION.md", "manuscript/finite-extremality.pdf",
             "manuscript/finite-extremality.tex", "manuscript/status.tex", "formal/README.md",
             "runs/dary/W3/unrestricted.md", "runs/dary/W3/certificate-counts.md",
             "runs/dary/W3/checkpoint-30.md", "runs/dary/W3/checkpoint-120.md"]
    for reviewer in ("U3one", "U3two", "U3three"):
        files.extend([f"runs/dary/reviews/{reviewer}/verdict.md", f"runs/dary/W3/recovery/{reviewer}-receipt.json"])
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        bundle = Path(temp) / "dary-history.bundle"
        subprocess.run(["git", "bundle", "create", str(bundle), "--all"], cwd=root, check=True)
        subprocess.run(["git", "bundle", "verify", str(bundle)], cwd=root, check=True, capture_output=True)
        with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            archive.write(bundle, bundle.name)
            archive.writestr("START-HERE.txt", f"""Finite extremality of even d-ary trees
Frozen mathematical argument: 0c0cff874213ae32c5f6d827b18b3248b24bf991
Included Git revision: {head}
Read manuscript/finite-extremality.pdf for the proof dossier and formal/README.md for the separate Lean status.
To recover the full source, checks, research history and original paper:
    git clone dary-history.bundle dary-research
    cd dary-research
    git checkout {head}
    python3 verify_unrestricted.py
    python3 verify_unrestricted.py --full --independent
Use Python 3.10+ on a POSIX host. No external publication or peer review is represented.
""")
            tree = set(subprocess.check_output(["git", "ls-tree", "-r", "--name-only", head], cwd=root, text=True).splitlines())
            for name in files:
                if name in tree:
                    archive.writestr(name, subprocess.check_output(["git", "show", f"{head}:{name}"], cwd=root))


if __name__ == "__main__":
    main()
