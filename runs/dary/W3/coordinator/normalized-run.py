"""Execute guarded terminal-width coverage; independently check each sum in inventory."""
import argparse,concurrent.futures,json,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parents[3]
parser=argparse.ArgumentParser()
parser.add_argument('dlo',type=int);parser.add_argument('dhi',type=int)
parser.add_argument('--live',action='store_true')
args=parser.parse_args()
dstd=here/'normalized-v2-data'
dstd.mkdir(exist_ok=True)
def go(entry):
    d,j,lo,hi=entry
    dest=dstd/f'{d}-{j}-{lo}-{hi}'
    inp=json.dumps(entry).encode()
    cmd=[sys.executable,str(root/'execute.py'),str(here/'normalized.py'),'--seconds','30','--steps','2000000']
    if args.live: cmd+=['--run-dir',str(here.parents[1])]
    if not args.live or not dest.with_suffix('.exit').exists():
        r=subprocess.run(cmd,input=inp,capture_output=True,timeout=45)
        for ext,data in [('in',inp),('out',r.stdout),('err',r.stderr),('exit',str(r.returncode).encode())]:
            f=dest.with_suffix('.'+ext)
            if args.live:f.write_bytes(data)
            else:assert f.read_bytes()==data,f
    if int(dest.with_suffix('.exit').read_bytes()):
        if lo==hi or b'limit' not in dest.with_suffix('.err').read_bytes() and b'budget' not in dest.with_suffix('.err').read_bytes() and b'bound' not in dest.with_suffix('.err').read_bytes(): raise ValueError((entry,dest.with_suffix('.err').read_text()))
        a=(lo+hi)//2
        return [(d,j,lo,a),(d,j,a+1,hi)]
    return []
jobs=[]
for d in range(args.dlo,args.dhi+1):
    base=(24+d-1)//d
    for j in range(base,d*base):
        for lo in range(j,24*(j+1),64):
            jobs.append((d,j,lo,min(24*(j+1)-1,lo+63)))
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    while jobs:
        jobs=[new for result in pool.map(go,jobs) for new in result]
print('Finished guarded terminal attempts',args.dlo,args.dhi)
