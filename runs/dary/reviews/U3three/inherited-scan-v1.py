"""Independent checks of prescribed finite subdomains of inherited proof steps."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from math import comb
import json
mod=SourceFileLoader('independent_scan',str(Path(__file__).with_name('full-scan-v1.py'))).load_module() if False else None
import runpy
framework=runpy.run_path(str(Path(__file__).with_name('full-scan-v1.py')))
profile=framework['profile']; poly=framework['polynomial']

def third():
    pairs=costs=0; smallest=None
    for d in range(4,61):
        F=profile(d)
        for s in range(2,30):
            factors=[(F(2,s),F(3,s))]*(d-2)
            static=poly(factors)
            for x in range(max(d+1,s+2),2*s+4):
                pairs+=1
                old=poly([(F(2,s),F(3,s)),(F(2,x),F(3,x))]); new=poly([(F(2,s+1),F(3,s+1)),(F(2,x-1),F(3,x-1))]); diff=[a-b for a,b in zip(new,old)]
                assert min(diff)>=0,(d,s,x)
                for b in range(1,min(d,x-2*d)+1):
                    k=2*d+b
                    net=sum(diff[i]*static[b-i] for i in range(3) if 0<=b-i<=d-2)+F(k,s+1)-F(k,s)+F(k,x-1)-F(k,x)
                    assert net>=0,(d,s,x,b); costs+=1; smallest=net if smallest is None else min(smallest,net)
    return [pairs,costs,smallest]

def symbolic():
    def values(case,u,v):
        if case==0: m=2+u; d=m+1+v
        elif case==1: m=d=3+u
        else: r=1+u; d=2*r+1+v; m=d+r
        def f(t): return comb(t,2)
        def g(t): return (comb(t,3) if t>=3 else 0)-max(0,t-d)*(t-2)
        kf=f(m)**2-f(m-1)*f(m+1); kg=g(m)**2-g(m-1)*g(m+1); mixed=2*f(m)*g(m)-f(m-1)*g(m+1)-g(m-1)*f(m+1)
        return [kf,kg,f(m)*mixed-g(m)*kf,f(m)*g(m+1)-g(m)*f(m+1)]
    nonzero=0; total=0
    for case in range(3):
        for i in range(9):
            for j in range(9):
                for component in range(4):
                    if case==1 and j: continue
                    coeff=sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*values(case,a,b)[component] for a in range(i+1) for b in range(j+1))
                    assert coeff>=0,(case,component,i,j); nonzero+=bool(coeff); total+=1
    return [total,nonzero]

def ternary():
    d=3; F=profile(3); rows=0; pairs=0; middle_visits=0; direct=0
    for p in range(5,24):
        for s in range(p,64*p):
            rows+=1; fs,gs=F(p,s),F(p+1,s); f1,g1=F(p,s+1),F(p+1,s+1)
            for x in range(s+2, ((2*(p+1)*(s+p)-1)//(2*p-1))+1):
                pairs+=1; fx,gx=F(p,x),F(p+1,x); fu,gu=F(p,x-1),F(p+1,x-1)
                ff=f1*fu-fs*fx; gg=g1*gu-gs*gx; mix=f1*gu+g1*fu-fs*gx-gs*fx
                for b in [1,2]:
                    k=3*p+b; cost=F(k,x)-F(k,x-1)-F(k,s+1)+F(k,s)
                    A,B=(mix,ff) if b==1 else (gg,mix)
                    if A*(fs if A>=0 else fx)+B*(gs if B>=0 else gx)>=cost: continue
                    for m in range(s,x+1):
                        middle_visits+=1
                        if A*F(p,m)+B*F(p+1,m)>=cost: continue
                        direct+=1
                        root=F(k,s)+F(k,m)+F(k,x)+poly([(fs,gs),(F(p,m),F(p+1,m)),(fx,gx)])[b]
                        assert root<=F(k,s+m+x),(p,s,m,x,b)
    return [rows,pairs,middle_visits,direct]

if __name__=='__main__':
    for fn in [third,symbolic,ternary]: print(json.dumps({fn.__name__:fn()}),flush=True)
