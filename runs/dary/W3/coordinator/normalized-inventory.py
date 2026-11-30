"""Check each recorded terminal interval against the entire normalized domain."""
from pathlib import Path
import json

here=Path(__file__).resolve().parent
covered={}
totals=[0]*4
jobs=0
for f in (here/'normalized-v2-data').glob('*.in'):
    exit_path=f.with_suffix('.exit')
    if not exit_path.exists() or int(exit_path.read_bytes())!=0: continue
    d,j,lo,hi,counts,misses=json.loads(f.with_suffix('.out').read_bytes())
    assert [d,j,lo,hi]==json.loads(f.read_bytes()) and not misses,(f,misses)
    states=covered.setdefault((d,j),set())
    assert not states.intersection(range(lo,hi+1)),f
    states.update(range(lo,hi+1))
    p=d*j
    num=(d-1)*(p+1)
    den=(d-1)*p-1
    cells=sum((num*(s+j+2)-1)//den-s+1 for s in range(lo,hi+1))
    assert cells==sum(counts) and min(counts)>=0,(f,cells,counts)
    totals=[a+b for a,b in zip(totals,counts)]
    jobs+=1
wanted={(d,j) for d in range(4,12) for j in range((24+d-1)//d,d*((24+d-1)//d))}
assert set(covered)==wanted
for d,j in wanted: assert covered[(d,j)]==set(range(j,24*(j+1))), (d,j)
print(json.dumps({'jobs':jobs,'degree_width_pairs':len(wanted),'rows':sum(map(len,covered.values())),'cells':sum(totals),'categories':totals}))
