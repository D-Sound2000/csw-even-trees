import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys
here=Path(__file__).resolve().parent
root=here.parents[2]
live='--live' in sys.argv
folder=here/'jobs'
folder.mkdir(exist_ok=True)
def run(job):
    p,a,b=job
    cmd=[sys.executable,str(root/'execute.py'),str(here/'check.py'),'--seconds','30','--steps','2000000']
    if live:cmd+=['--run-dir',str(here.parent)]
    stem=folder/f'{p}-{a}-{b}'
    inp=json.dumps(job).encode()
    if live and '--resume' in sys.argv and stem.with_suffix('.exit').exists():
        assert stem.with_suffix('.in').read_bytes()==inp
        if int(stem.with_suffix('.exit').read_bytes()) == 0 and isinstance(json.loads(stem.with_suffix('.out').read_bytes())[0],int):
            return []
        if a==b: raise RuntimeError(str(job))
        return [(p,a,(a+b)//2),(p,(a+b)//2+1,b)]
    proc=subprocess.run(cmd,input=inp,capture_output=True,timeout=39)
    for ext,v in [('in',inp),('out',proc.stdout),('err',proc.stderr),('exit',str(proc.returncode).encode())]:
        path=stem.with_suffix('.'+ext)
        if live:path.write_bytes(v)
        else:assert path.read_bytes()==v, path
    if proc.returncode or not isinstance(json.loads(proc.stdout)[0],int):
        if a==b:raise RuntimeError(str(job)+str(proc.stderr)+str(proc.stdout))
        return [(p,a,(a+b)//2),(p,(a+b)//2+1,b)]
    return []
todo=[(p,a,min(64*p-1,a+7)) for p in range(5,24) for a in range(p,64*p,8)]
with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
    while todo:todo=[j for result in pool.map(run,todo) for j in result]
print('PASS: all conditional mixed bases, p=5..23, s=p..64p-1')
