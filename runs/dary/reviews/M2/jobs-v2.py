"""Administrative batch driver. Mathematical predicates execute only in execute.py."""
import argparse,concurrent.futures,json,subprocess,sys,time
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('group',choices=('mixed','tp','scalar','pilot'))
p.add_argument('--jobs',type=int,default=3)
p.add_argument('--version',default='v1')
args=p.parse_args()
root=Path.cwd()
base=root/'runs/dary/reviews/M2'
if args.group=='pilot':
    jobs=[[0,3,5,20000,20089],[1,3,11,40000,40139],[2,4,19,300,389]]
else:
    jobs=[]
    def blocks(mode,d,j,start,stop,step):
        for n in range(start,stop+1,step):
            jobs.append([mode,d,j,n,min(stop,n+step-1)])
    if args.group=='mixed':
        for j,S in enumerate([64,192,512,1280,24576],1):
            blocks(0,3,j,1,S-1,90)
        for j in range(6,18):
            blocks(0,3,j,1,12*(j+1)+2,90)
    elif args.group=='scalar':
        for j,S in zip([4,5,7,8,10,11],[512,1280,7168,16384,40960,45056]):
            blocks(1,3,j,1,S-1,140)
    else:
        for d in range(3,18):
            for j in range(2,21 if d<=10 else 8):
                if d>=11 and j>=d or j<d and j>=8:
                    continue
                blocks(2,d,j,max(j+1,d*(j-1)),2*j*j-1,90)
out=base/(args.group+'-'+args.version)
out.mkdir(exist_ok=False)
(out/'jobs.json').write_text(json.dumps(jobs))
def run(z):
    ix,data=z
    inf=out/(str(ix)+'.in')
    inf.write_text(json.dumps(data)+'\n')
    if time.time()>1796062100:
        raise RuntimeError('job launch cutoff')
    cmd=[sys.executable,'execute.py',str(base/'count-v2.py'),'--steps','2000000','--seconds','30','--run-dir','runs/dary','--deadline','1796062150']
    proc=subprocess.run(cmd,input=inf.read_bytes(),capture_output=True,timeout=36)
    pref=out/str(ix)
    pref.with_suffix('.out').write_bytes(proc.stdout)
    pref.with_suffix('.err').write_bytes(proc.stderr)
    pref.with_suffix('.status').write_text(str(proc.returncode)+'\n')
    ok=proc.returncode==0 and json.loads(proc.stdout)==['pass',*data,data[-1]-data[-2]+1]
    return ix,ok
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    results=list(pool.map(run,enumerate(jobs)))
bad=[i for i,ok in results if not ok]
(out/'summary.json').write_text(json.dumps({'jobs':len(results),'failed':bad})+'\n')
print(len(results),bad[:20],flush=True)
