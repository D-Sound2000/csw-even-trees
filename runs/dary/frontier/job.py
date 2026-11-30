"""Reproduce bounded terminal-coefficient tests. Default is offline replay."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent
root=base.parents[2]
parser=argparse.ArgumentParser()
parser.add_argument('d',type=int)
parser.add_argument('t',type=int)
parser.add_argument('--live',action='store_true')
args=parser.parse_args()
floor=args.t//(args.d-1)+1
folder=base/f'd{args.d}-t{args.t}'
if args.live:
    folder.mkdir(exist_ok=False)
for q in range(floor,args.d*floor):
    params={'d':args.d,'t':args.t,'q':q}
    body=json.dumps(params).encode()
    input_path=folder/f'{q}.input.json'
    if args.live: input_path.write_bytes(body)
    else: assert input_path.read_bytes()==body
    cmd=[sys.executable,str(root/'execute.py'),str(base/'terminal.py'),'--seconds','30','--steps','2000000']
    if args.live: cmd.extend(['--run-dir',str(base.parent)])
    proc=subprocess.run(cmd,input=body,capture_output=True,timeout=40)
    for suffix,value in [('out',proc.stdout),('err',proc.stderr),('exit',str(proc.returncode).encode())]:
        path=folder/f'{q}.{suffix}'
        if args.live: path.write_bytes(value)
        else: assert path.read_bytes()==value
    if proc.returncode or json.loads(proc.stdout).get('status')!='pass':
        sys.exit(f'Inconclusive or falsified q={q}: {proc.stdout!r} {proc.stderr!r}')
print(f'PASS d={args.d} t={args.t} q={floor}..{args.d*floor-1}')
