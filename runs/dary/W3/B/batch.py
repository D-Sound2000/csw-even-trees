import concurrent.futures
import json
import subprocess
import sys
from pathlib import Path

here=Path(__file__).resolve().parent
run=here.parent.parent
root=run.parent.parent
out=here/'base-v2'
out.mkdir(exist_ok=True)
def launch(job):
    d,p,lo,hi=job
    prefix=out/('%02d-%02d-%04d-%04d'%tuple(job))
    pp=prefix.with_suffix('.in')
    pp.write_text(json.dumps(job)+'\n')
    raw=subprocess.run([sys.executable,str(root/'execute.py'),str(here/'base-v2.py'),'--seconds','30','--steps','2000000','--run-dir',str(run)],input=pp.read_bytes(),capture_output=True,timeout=36)
    for suffix,data in [('.out',raw.stdout),('.err',raw.stderr),('.exit',str(raw.returncode).encode())]:
        prefix.with_suffix(suffix).write_bytes(data)
    if raw.returncode:
        if lo==hi:raise RuntimeError((job,raw.stderr))
        mid=(lo+hi)//2
        return [[d,p,lo,mid],[d,p,mid+1,hi]]
    res=json.loads(raw.stdout)
    assert res[:4]==job
    assert sum(res[5])+sum(b-a+1 for s,a,b in res[6])==res[4]
    return []
jobs=[[d,p,p,24*p-1] for d in range(4,12) for p in range(3,d*((24+d-1)//d))]
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    while jobs: jobs=[task for child in pool.map(launch,jobs) for task in child]
