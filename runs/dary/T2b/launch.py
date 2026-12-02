from pathlib import Path
import concurrent.futures, json, subprocess, sys
root=Path('runs/dary/T2b')
out=root/'outputs'
name=sys.argv[1]
jobs=json.loads((root/(name+'-jobs.json')).read_text())
script=root/sys.argv[2]
def one(it):
    idx,payload=it
    stem=out/(name+'-'+str(idx))
    stem.with_suffix('.json').write_text(json.dumps(payload)+'\n')
    with stem.with_suffix('.json').open() as i,stem.with_suffix('.out').open('w') as o,stem.with_suffix('.err').open('w') as e:
        p=subprocess.run([sys.executable,'execute.py',str(script),'--run-dir','runs/dary','--seconds','30','--steps','2000000'],stdin=i,stdout=o,stderr=e)
    stem.with_suffix('.status').write_text(str(p.returncode)+'\n')
    if p.returncode: return ['error',idx,stem.with_suffix('.err').read_text().strip()]
    x=json.loads(stem.with_suffix('.out').read_text())
    if 'fail' in x: return ['fail',idx,x]
    return None
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as executor:
    print([r for r in executor.map(one, enumerate(jobs)) if r is not None])
