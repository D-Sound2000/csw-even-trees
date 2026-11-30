"""Replay a finite base for capacity-restricted log concavity, with optional live collection."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent
root=base.parents[2]
parser=argparse.ArgumentParser()
parser.add_argument('d',type=int)
parser.add_argument('numerator',type=int)
parser.add_argument('denominator',type=int)
parser.add_argument('--live',action='store_true')
args=parser.parse_args()
d,P,Q=args.d,args.numerator,args.denominator
assert Q<P<d*Q
J=(d*Q+P+(d*Q-P)-1)//(d*Q-P)
folder=base/f'dense-{d}-{P}-{Q}'
if args.live: folder.mkdir(exist_ok=False)
for j in range(1,J):
    cap=(P*(j+1)+Q-1)//Q
    body=json.dumps({'d':d,'q':j,'t':cap-j-1}).encode()
    stem=folder/str(j)
    if args.live: stem.with_suffix('.input.json').write_bytes(body)
    else: assert stem.with_suffix('.input.json').read_bytes()==body
    cmd=[sys.executable,str(root/'execute.py'),str(base/'terminal.py'),'--seconds','30','--steps','2000000']
    if args.live: cmd.extend(['--run-dir',str(base.parent)])
    proc=subprocess.run(cmd,input=body,capture_output=True,timeout=40)
    for ext,data in [('.out',proc.stdout),('.err',proc.stderr),('.exit',str(proc.returncode).encode())]:
        if args.live: stem.with_suffix(ext).write_bytes(data)
        else: assert stem.with_suffix(ext).read_bytes()==data
    if proc.returncode or json.loads(proc.stdout).get('status')!='pass':
        sys.exit(f'Not certified at j={j}: {proc.stdout!r} {proc.stderr!r}')
print(f'PASS d={d}, slope={P}/{Q}, base j=1..{J-1}')
