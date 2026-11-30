"""Independent CPython replay of every finite boundary pair, no discovery imports."""
from fractions import Fraction
from itertools import combinations, permutations
from math import prod
import json


def assignments(k):
    q,r=divmod(k,3)
    return sorted(set(permutations([q]*(3-r)+[q+1]*r)))


def counts(limit, target):
    patterns={k:assignments(k) for k in range(2,target+1)}
    f=[[0]*(limit+1) for _ in range(target+1)]
    f[0]=[1]*(limit+1)
    f[1]=list(range(limit+1))
    for n in range(2,limit+1):
        q,r=divmod(n,3)
        a,b,c=[q]*(3-r)+[q+1]*r
        for k in range(2,min(n,target)+1):
            f[k][n]=f[k][a]+f[k][b]+f[k][c]+sum(f[i][a]*f[j][b]*f[l][c] for i,j,l in patterns[k])
    return f


def leaf_tree(n, offset):
    if n==1:
        return offset
    q,r=divmod(n,3)
    parts=[]
    for count in [q]*(3-r)+[q+1]*r:
        if count:
            parts.append(leaf_tree(count,offset)); offset+=count
    return tuple(parts)


def induced(tree,chosen):
    if type(tree) is int:
        return 'L' if tree in chosen else ''
    sons=sorted(filter(None,(induced(v,chosen) for v in tree)))
    if len(sons)<2:
        return ''.join(sons)
    return '('+','.join(sons)+')'


def small_controls(f):
    checks=0
    for n in range(1,14):
        host=leaf_tree(n,0)
        for k in range(1,n+1):
            target=induced(leaf_tree(k,0),set(range(k)))
            direct=sum(induced(host,set(a))==target for a in combinations(range(n),k))
            assert direct==f[k][n], (k,n,direct,f[k][n])
            checks+=1
    return checks


def check_column(f,k,S):
    p,b=divmod(k,3)
    high=p+bool(b)
    rows=0
    pairs=0
    extrema=[]
    min_score=None
    fs,gs,parent=f[p],f[p+1],f[k]
    for s in range(p,S):
        x=s+2
        last=None
        # Use the strict far-bound predicate directly, without integer floor division.
        while x*(2*p-1)<2*high*(s+p):
            mid_coefficients=[]
            # Coefficients of the unchanged middle factor. Compute (new−old)
            # products directly. This has no interval bounds or interval subdivision.
            if b in (0,1):
                ff=fs[s+1]*fs[x-1]-fs[s]*fs[x]
                mid_coefficients.append((ff,fs[s] if b==0 else gs[s]))
            if b in (1,2):
                mixed=(fs[s+1]*gs[x-1]+gs[s+1]*fs[x-1]
                       -fs[s]*gs[x]-gs[s]*fs[x])
                mid_coefficients.append((mixed,fs[s] if b==1 else gs[s]))
            if b==2:
                gg=gs[s+1]*gs[x-1]-gs[s]*gs[x]
                mid_coefficients.append((gg,fs[s]))
            assert all(delta>=0 for delta,_ in mid_coefficients),(k,s,x,mid_coefficients)
            change=(parent[s+1]+parent[x-1]-parent[s]-parent[x]
                    +sum(delta*weight for delta,weight in mid_coefficients))
            assert change>=0,(k,s,x,change)
            min_score=change if min_score is None else min(change,min_score)
            pairs+=1; last=x; x+=1
        rows+=1
        if s in (p,S-1):
            extrema.append([s,last,x])
    return {'k':k,'s_rows':rows,'tested_pairs':pairs,'minimum_signed_transfer_at_m_equal_s':min_score,'first_and_last_rows':[e for e in extrema]}


def solve():
    caps={13:2560,14:2560,15:3072}
    limit=max((2*(k//3+bool(k%3))*(S-1+k//3))//(2*(k//3)-1)+1 for k,S in caps.items())
    table=counts(limit,max(caps))
    for row in table[1:]:
        assert all(a<=b for a,b in zip(row,row[1:]))
    return {'table_capacity':limit,'explicit_leaf_subset_controls':small_controls(table),'columns':[check_column(table,k,S) for k,S in caps.items()]}


if __name__=='__main__':
    print(json.dumps(solve(),sort_keys=True))
