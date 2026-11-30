"""Independent exact finite audit. Run with the standard Python interpreter."""
from functools import lru_cache
from math import comb
from itertools import product, combinations
import json


def multiply(factors):
    a=[1]
    for v,w in factors:
        a=[p*v+q*w for p,q in zip(a+[0],[0]+a)]
    return a


def make_value(d):
    @lru_cache(None)
    def value(k,n):
        if k==0: return 1
        if k==1: return n
        if k>n: return 0
        if n<=d: return comb(n,k)
        p,b=divmod(k,d)
        sizes=[(n+i)//d for i in range(d)]
        children=multiply((value(p,t),value(p+1,t)) for t in sizes)
        return children[b]+sum(value(k,t) for t in sizes)
    return value


def profiles(d,p,limit):
    value=make_value(d)
    fs=[value(p,t) for t in range(limit+1)]
    gs=[value(p+1,t) for t in range(limit+1)]
    return value,fs,gs


def box(d,p,s,x,value,f,g):
    mids=d-2
    deficits=[value(i,x)-value(i,x-1)-value(i,s+1)+value(i,s) for i in range(d*p,d*(p+1))]
    for v in range(mids+1):
        endpoint=[s]*(mids-v)+[x]*v
        old=multiply((f[t],g[t]) for t in [s,x]+endpoint)
        new=multiply((f[t],g[t]) for t in [s+1,x-1]+endpoint)
        for b,cost in enumerate(deficits):
            assert cost>=0
            assert (new[b]-old[b])*f[s]**v >= cost*f[x]**v,(d,p,s,x,v,b)
    return (d-1)*d


def low(d):
    total=[0]*4
    rows=vertices=0
    last=d*((24+d-1)//d)
    for p in range(3,last):
        den=(d-1)*p-1
        max_x=lambda s: ((d-1)*(p+1)*(s+p)-1)//den
        value,f,g=profiles(d,p,max_x(24*p)+2)
        dense=min(d*p-1,(max(d,6)*(p+1)+1)//2)
        for s in range(p,24*p):
            rows+=1
            static=(d-1)*s
            lo_x=s+2
            hi_x=max_x(s)
            paid=f[s]**(d-2)*g[s]
            for x in range(lo_x,hi_x+1):
                if x<=dense: 
                    total[0]+=1
                    continue
                if f[s+1]*g[x-1]*static>=f[s]*g[x]*(static+1):
                    total[1]+=1
                    continue
                if g[s]:
                    u=d//2
                    v=d-u-1
                    den2=v*g[s]*f[x]
                    num2=(u+v)*g[s]*f[x]-u*g[x]*f[s]
                    a=(x+d-1)//d
                    if num2>=0 and (x<d*p or not f[a] or num2*paid>=den2*f[a]**(d-2)*g[x-2]):
                        total[2]+=1
                        continue
                vertices+=box(d,p,s,x,value,f,g)
                total[3]+=1
    return rows,total,vertices


def normalized(d):
    entry=(24+d-1)//d
    e=10**6
    rows=0
    total=[0]*4
    for j in range(entry,d*entry):
        m=d*j
        max_x=lambda s: ((d-1)*(m+1)*(s+j+2)-1)//((d-1)*m-1)
        _,f,g=profiles(d,j,max_x(24*(j+1))+2)
        for s in range(j,24*(j+1)):
            rows+=1
            cap=24*(j+1)
            assert j<=s<cap
            for x in range(s,max_x(s)+1):
                if 2*(x+1)<=max(d,6)*j:
                    total[0]+=1
                    continue
                assert s>j,(d,j,s,x)
                y=(d-1)*d*s
                if e*y*f[s+1]*g[x]>=(e+1)*(y+1)*f[s]*g[x+1]:
                    total[1]+=1
                    continue
                top=(e+1)*g[x+1]*f[s]
                bottom=e*g[s]*f[x+1]
                if top<=2*bottom and x+1<=d*j:
                    total[2]+=1
                    continue
                D=1+(d-1)*(d*s-2*(x+1))
                assert D>=1 and top<2*bottom,(d,j,s,x)
                T=sum(comb(D,i)*j**i*(s+1)**(3-i) for i in range(4) if i<=D)
                assert T*(2*bottom-top)>=4*bottom*(s+1)**3,(d,j,s,x)
                total[3]+=1
    return rows,total


def dense():
    out=[]
    for d,last in [(4,6),(5,3)]:
        value=make_value(d)
        pairs=0
        for j in range(1,last+1):
            for x in range(3*(j+1)+1):
                f=lambda t:value(j,t)
                g=lambda t:value(j+1,t)
                if x: assert g(x)*f(x-1)>=g(x-1)*f(x)
                for s in range(x-1):
                    pairs+=1
                    old=multiply(((f(s),g(s)),(f(x),g(x))))
                    new=multiply(((f(s+1),g(s+1)),(f(x-1),g(x-1))))
                    assert all(v>=u for u,v in zip(old,new))
        out.append(pairs)
    return out


def explicit_trees():
    from itertools import count
    def even(d,n,ids):
        if n==1: return next(ids)
        return tuple(even(d,t,ids) for t in [(n+i)//d for i in range(d)] if t)
    def induce(tree,S):
        if isinstance(tree,int): return 'o' if tree in S else ''
        kept=sorted(v for child in tree if (v:=induce(child,S)))
        return '('+''.join(kept)+')' if len(kept)>1 else ''.join(kept)
    cells=0
    for d in range(2,9):
        value=make_value(d)
        for n in range(1,13):
            tree=even(d,n,count())
            for k in range(1,n+1):
                target=induce(even(d,k,count()),set(range(k)))
                actual=sum(induce(tree,set(indices))==target for indices in combinations(range(n),k))
                assert actual==value(k,n),(d,k,n,actual,value(k,n))
                cells+=1
    return cells


if __name__=='__main__':
    print(json.dumps({'dense':dense(),'leaf_subset_cases':explicit_trees()}),flush=True)
    for d in range(4,12):
        print(json.dumps({'d':d,'low':low(d),'normalized':normalized(d)}),flush=True)
