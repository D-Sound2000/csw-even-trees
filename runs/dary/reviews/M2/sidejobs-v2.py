"""Administrative versioned launcher for bounded independent checkers."""
import concurrent.futures,json,subprocess,sys,time
from pathlib import Path
base=Path('runs/dary/reviews/M2')
name=sys.argv[1]
version=sys.argv[2] if len(sys.argv)>2 else 'v1'
target=base/(name+'-'+version+'.py')
out=base/(name+'-results-'+version)
out.mkdir(exist_ok=False)
if name=='constants':
    inputs=[[]]
elif name=='strip':
    inputs=[[c,w] for c in range(3) for w in range(4)]
elif name=='switch':
    inputs=[[g,h,r,s,mode] for g in range(3) for h in range(3) for r in range(3) for s in range(3) for mode in range(3) if g or r<=s]
elif name=='cutoff':
    pp=base.parent.parent/'cutoffs'
    inputs=[]
    for item in sorted(pp.glob('d*k*.out')):
        if item.read_text().strip():
            val=json.loads(item.read_text())
            inputs.append([val[key] for key in ['d','k','smallest_branch_cutoff','max_unchecked_child','max_remainder_total','doublings']])
elif name=='control':
    inputs=[[]]
else:
    raise ValueError(name)
(out/'jobs.json').write_text(json.dumps(inputs))
def launch(job):
    ix,data=job
    prefix=out/str(ix)
    path=prefix.with_suffix('.in')
    path.write_text(json.dumps(data)+'\n')
    if time.time()>1796062100:
        raise RuntimeError('job launch cutoff')
    p=subprocess.run([sys.executable,'execute.py',str(target),'--run-dir','runs/dary','--steps','2000000','--seconds','30','--deadline','1796062150'],input=path.read_bytes(),capture_output=True,timeout=36)
    prefix.with_suffix('.out').write_bytes(p.stdout)
    prefix.with_suffix('.err').write_bytes(p.stderr)
    prefix.with_suffix('.status').write_text(str(p.returncode)+'\n')
    return ix,p.returncode==0 and json.loads(p.stdout)[0]=='pass'
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    results=list(pool.map(launch,enumerate(inputs)))
bad=[i for i,ok in results if not ok]
(out/'summary.json').write_text(json.dumps({'jobs':len(results),'failed':bad})+'\n')
print(len(results),bad)
