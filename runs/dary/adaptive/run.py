"""Guarded proof jobs for a root block. Replays and collection use identical math."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parents[3]
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('k',type=int)
p.add_argument('cut',type=int)
p.add_argument('--step',type=int,default=5)
p.add_argument('--begin',type=int)
p.add_argument('--live',action='store_true')
args=p.parse_args()
out=here/f'k{args.k}-S{args.cut}-step{args.step}'
if args.begin is not None: out=here/(out.name+f'-from{args.begin}')
if args.live: out.mkdir(exist_ok=False)
for s in range(args.k//3 if args.begin is None else args.begin,args.cut,args.step):
    val={'k':args.k,'lo':s,'hi':min(s+args.step-1,args.cut-1)}
    inp=json.dumps(val).encode()
    cmd=[sys.executable,str(root/'execute.py'),str(here/'check.py'),'--seconds','30','--steps','2000000']
    if args.live:cmd+=['--run-dir',str(here.parent)]
    proc=subprocess.run(cmd,input=inp,capture_output=True,timeout=40)
    for ext,data in [('json',inp),('out',proc.stdout),('err',proc.stderr),('exit',str(proc.returncode).encode())]:
        f=out/f'{s}.{ext}'
        if args.live:f.write_bytes(data)
        else:assert f.read_bytes()==data
    if proc.returncode or 'pairs' not in json.loads(proc.stdout):
        sys.exit(f'Bound inconclusive at {s}: {proc.stderr!r} {proc.stdout!r}')
print(f'PASS k={args.k} minimum branches {args.k//3}..{args.cut-1}')
