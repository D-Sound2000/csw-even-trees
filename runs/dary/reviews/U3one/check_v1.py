"""Independent exact terminal recheck, visiting every endpoint in increasing order."""
import sys
from functools import cache
from math import comb
from collections import Counter


def table(d):
    @cache
    def F(i,n):
        if i==0: return 1
        if n<i: return 0
        if i==1: return n
        if n<=d: return comb(n,i)
        u,r=divmod(n,d)
        j,b=divmod(i,d)
        coeff=[1]+[0]*b
        for size in [u+1]*r+[u]*(d-r):
            lo,hi=F(j,size),F(j+1,size)
            coeff=[coeff[v]*lo+(coeff[v-1]*hi if v else 0) for v in range(b+1)]
        return coeff[b]+r*F(i,u+1)+(d-r)*F(i,u)
    return F


def norm(d):
    F=table(d); counts=Counter(); rows=0; widths=0; pairs=0
    for j in range((23+d)//d,d*((23+d)//d)):
        widths+=1
        for s in range(j,24*(j+1)):
            rows+=1
            f,g=F(j,s),F(j+1,s); fn=F(j,s+1)
            for x in range(s,((d-1)*(d*j+1)*(s+j+2)-1)//((d-1)*d*j-1)+1):
                pairs+=1
                if 2*(x+1)<=max(d,6)*j:
                    counts[1]+=1; continue
                assert s>j,(d,j,s,x)
                gx,gy=F(j+1,x),F(j+1,x+1); y=(d-1)*d*s
                if fn*gx*y*1000000 >= f*gy*(y+1)*1000001:
                    counts[2]+=1; continue
                # rho = A / B on the full rounded interval
                A=1000001*gy*f; B=1000000*F(j,x+1)*g
                if A<=2*B and x+1<=d*j:
                    counts[3]+=1; continue
                D=1+(d-1)*(d*s-2*(x+1)); den=s+1
                if A<2*B and D>=1:
                    bound=sum(comb(D,h)*j**h*den**(3-h) for h in range(min(3,D)+1))
                    if bound*(2*B-A)>=4*B*den**3:
                        counts[4]+=1; continue
                raise RuntimeError(('uncovered',d,j,s,x))
    return widths,rows,pairs,dict(counts)

if __name__=='__main__':
    for d in range(4,12): print(d,norm(d),flush=True)
