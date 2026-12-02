"""Check every finite-base endpoint pair, enumerate all actual middles in surviving cells."""
from check_v1 import table
from itertools import combinations_with_replacement
from collections import Counter


def gain(d,f,g,s,x):
    return (f(s+1)*f(x-1)-f(s)*f(x),f(s+1)*g(x-1)+g(s+1)*f(x-1)-f(s)*g(x)-g(s)*f(x),g(s+1)*g(x-1)-g(s)*g(x))


def direct(d,p,s,x,F,df):
    f=lambda v:F(p,v); g=lambda v:F(p+1,v)
    deficits=[F(d*p+b,x)-F(d*p+b,x-1)-F(d*p+b,s+1)+F(d*p+b,s) for b in range(d)]
    passes=0
    for mid in combinations_with_replacement(range(s,x+1),d-2):
        conv=list(df)
        for v in mid:
            lo=f(v);hi=g(v); old=conv
            conv=[(old[i] if i<len(old) else 0)*lo+(old[i-1] if i else 0)*hi for i in range(len(old)+1)]
        for b in range(d):
            assert conv[b]>=deficits[b],(d,p,s,x,b,mid,conv,deficits)
        passes+=1
    return passes


def base(d):
    F=table(d);counts=Counter(); rows=0; direct_mids=0; negative=None
    for p in range(3,d*((23+d)//d)):
        f=lambda v:F(p,v);g=lambda v:F(p+1,v)
        u=d//2; v=d-1-u
        for s in range(p,24*p):
            rows+=1
            y=(d-1)*s
            for x in range(s+2,((d-1)*(p+1)*(s+p)-1)//((d-1)*p-1)+1):
                if x<d*p and 2*x <= max(d,6)*(p+1)+1:
                    # 2*x <= N+1 gives x <= ceil(N/2) for integral N.
                    counts[1]+=1;continue
                if f(s+1)*g(x-1)*y>=f(s)*g(x)*(y+1):
                    counts[2]+=1;continue
                if g(s)>0:
                    a=(x+d-1)//d
                    B=v*g(s)*f(x); A=(v+u)*g(s)*f(x)-u*g(x)*f(s)
                    if A>=0 and (x<d*p or f(a)==0 or A*f(s)**(d-2)*g(s)>=B*f(a)**(d-2)*g(x-2)):
                        counts[3]+=1;continue
                counts[4]+=1
                df=gain(d,f,g,s,x)
                if negative is None and min(df)<0: negative=(p,s,x,df)
                direct_mids+=direct(d,p,s,x,F,df)
    return rows,dict(counts),direct_mids,negative

def dense(d):
    F=table(d); count=0
    for j in (range(1,7) if d==4 else range(1,4)):
        f=lambda v:F(j,v);g=lambda v:F(j+1,v)
        for x in range(3*(j+1)+1):
            if x>0: assert f(x-1)*g(x)>=f(x)*g(x-1),(d,j,x)
            for s in range(x-1):
                assert min(gain(d,f,g,s,x))>=0,(d,j,s,x)
                count+=1
    return count

if __name__=='__main__':
    for d in range(4,12): print(d,base(d),dense(d) if d<6 else '',flush=True)
