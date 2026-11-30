"""Run predeclared independent, resource-bounded arithmetic jobs and preserve all exits."""
import argparse
import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
CUTOFF = 1796062150

def run_job(work):
    label, checker, data, folder = work
    if time.time() >= CUTOFF - 32:
        raise RuntimeError("review cutoff")
    prefix = folder / label
    spec = prefix.with_suffix(".in.json")
    if spec.exists():
        raise FileExistsError(spec)
    spec.write_text(json.dumps(data)+"\n")
    result = subprocess.run([sys.executable, str(ROOT/"execute.py"), str(checker), "--seconds", "30",
        "--steps","2000000","--run-dir",str(ROOT/"runs"/"dary")],input=spec.read_bytes(),
        stdin=None,stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=35)
    prefix.with_suffix(".out.json").write_bytes(result.stdout)
    prefix.with_suffix(".err.txt").write_bytes(result.stderr)
    prefix.with_suffix(".status.txt").write_text(str(result.returncode)+"\n")
    return (label, result.returncode, result.stdout.decode().strip(), result.stderr.decode().strip())

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("config",type=Path)
    args=parser.parse_args()
    cfg=json.loads(args.config.read_text())
    folder=HERE/cfg["folder"]
    folder.mkdir(exist_ok=False)
    jobs=[(label,HERE/cfg["checker"],data,folder) for label,data in cfg["jobs"]]
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        for report in pool.map(run_job,jobs):
            print(json.dumps(report),flush=True)

if __name__=="__main__":
    main()
