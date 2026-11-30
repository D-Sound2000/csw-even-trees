"""Independent source convention check by walking literal subsets and suppressing unary nodes."""
from collections import Counter
from itertools import combinations
from functools import cache
from math import comb
from check_v1 import table

@cache
def even(d,n):
    if n==1: return ()
    q,r=divmod(n,d)
    caps=[q]*(d-r)+[q+1]*r
    return tuple(sorted(even(d,t) for t in caps if t))

def label(tree,ids):
    if not tree: return next(ids)
    return tuple(label(t,ids) for t in tree)

def induce(tree,sel):
    if isinstance(tree,int):return () if tree in sel else None
    children=[t for c in tree if (t:=induce(c,sel)) is not None]
    if len(children)<=1:return children[0] if children else None
    return tuple(sorted(children))

def count(d,shape,n,k):
    T=label(shape,iter(range(n)))
    target=even(d,k)
    return sum(induce(T,set(S))==target for S in combinations(range(n),k))

for d in [2,3,4,5]:
    F=table(d); subsets=0;cells=0
    for n in range(1,13):
        for k in range(1,n+1):
            answer=count(d,even(d,n),n,k)
            assert answer==F(k,n),(d,k,n,answer,F(k,n))
            subsets+=comb(n,k);cells+=1
    print(d,cells,subsets)
answers=[]
for caps in [[1,1,1,13],[1,1,2,12],[4,4,4,4]]:
    answers.append(count(4,tuple(even(4,i) for i in caps),16,13))
assert answers==[1,0,256],answers
print('real-host control',answers)
