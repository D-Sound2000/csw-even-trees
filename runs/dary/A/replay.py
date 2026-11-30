"""Offline replay of an exact archived job, a whole group, or a quick sample."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tarfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("group", help="group name from exact-runs.index.json, or smoke")
p.add_argument("--job",type=int,help="zero-based job index")
args=p.parse_args()
index=json.loads((HERE/"exact-runs.index.json").read_bytes())
archive=HERE/"exact-runs.tar.gz"
if hashlib.sha256(archive.read_bytes()).hexdigest()!=index["archive_sha256"]:
    sys.exit("Archive hash mismatch")
if args.group=="smoke":
    todo=[("scan1",13),("bridge1",0),("perhost1",0),("perhost1",8),("smoothing1",0),("dichotomy1",310),("switch1",8),("high1",0),("lift1",0)]
else:
    count=index["groups"][args.group]["jobs"]
    todo=[(args.group,i) for i in range(count) if args.job in (None,i)]
    if not todo:
        sys.exit("No matching job")
with tarfile.open(archive,"r:gz") as t:
    for group,i in todo:
        record=index["groups"][group]
        script=HERE/record["program"]
        if hashlib.sha256(script.read_bytes()).hexdigest()!=record["program_sha256"]:
            sys.exit("Program hash mismatch: "+str(script))
        base=group+"/"+str(i).zfill(4)
        def member(suffix):return t.extractfile(base+suffix).read()
        command=[sys.executable,str(ROOT/"execute.py"),str(script),"--seconds","30","--steps","2000000"]
        proc=subprocess.run(command,input=member(".input.json"),capture_output=True,timeout=40)
        expected=int(member(".exit"))
        if proc.returncode!=expected or proc.stdout!=member(".output.json") or proc.stderr!=member(".stderr"):
            sys.exit(f"Replay mismatch {base}: status {proc.returncode}, expected {expected}")
print(f"PASS {len(todo)} archived job(s)")
