"""Read immutable certificate records and independently check completeness of the indexing."""
from pathlib import Path
import json, subprocess
from collections import Counter
here=Path(__file__).resolve().parent
run=here.parent.parent
root=run.parent.parent
pin='c0474ad7474622a7a6a19d94fb87acec640cbd76'
prefix='runs/dary/'
scopes=['baseblock','S2/terminal-rigorous','adaptive','mixed-seed','cutoffs','S2','seeds','frontier','localization']
paths=[prefix+x for x in scopes]
subprocess.run(['git','diff','--exit-code',pin,'--',*paths],cwd=root,check=True,stdout=subprocess.DEVNULL)
tracked=set(subprocess.check_output(['git','ls-tree','-r','--name-only',pin,'--',*paths],cwd=root,text=True).splitlines())
def contents(path):
    assert str(path.relative_to(root)) in tracked,path
    return json.loads(path.read_bytes())
seen=Counter()
paircount=0
passed=0
for pp in sorted((run/'baseblock/jobs').glob('*.in')):
    p,lo,hi=contents(pp)
    if contents(pp.with_suffix('.exit'))!=0: continue
    rec=contents(pp.with_suffix('.out'))
    assert len(rec)==7 and rec[:3]==[p,lo,hi]
    num=0
    for s in range(lo,hi+1):
        seen[(p,s)]+=1
        lim=(2*(p+1)*(s+p)-1)//(2*p-1)
        num+=max(0,lim-s-1)
    assert num==rec[3]
    paircount+=num;passed+=1
assert seen==Counter((p,s) for p in range(5,24) for s in range(p,64*p))
terminal=Counter()
hits=[0]*4
jobs=0
for pp in sorted((run/'S2/terminal-rigorous').glob('3-*.in')):
    j,lo,hi,z=contents(pp)
    if not 8<=j<=23:continue
    assert z==3 and contents(pp.with_suffix('.exit'))==0
    r=contents(pp.with_suffix('.json'))
    assert r[:4]==[j,lo,hi,z] and r[-2:]==[0,[]]
    for s in range(lo,hi+1):terminal[j,s]+=1
    num=sum((2*(3*j+1)*(s+j+2)-1)//(6*j-1)-s+1 for s in range(lo,hi+1))
    assert num==sum(r[4])
    for i in range(4):hits[i]+=r[4][i]
    jobs+=1
assert terminal==Counter((j,s) for j in range(8,24) for s in range(j,13*(j+1)+1))
print(json.dumps({'baseblock_passes':passed,'baseblock_pairs':paircount,'terminal_jobs':jobs,'terminal_hits':hits,'terminal_cells':sum(hits)}))
