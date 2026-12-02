"""Standalone exact verification of the finite bases, using a bottom-up table.

No use of the discovery checker, interval bisection or its memoized recurrence.
Run from a clean checkout with Python 3. Read-only and deterministic.
"""
from math import comb
import json

def table(pmax, max_capacity):
    rows = [None, list(range(max_capacity+1)), [comb(t,2) for t in range(max_capacity+1)]]
    for k in range(3,3*pmax+3):
        p,b=divmod(k,3)
        f=rows[p]
        g=rows[p+1]
        row=[0]*(max_capacity+1)
        for n in range(k,max_capacity+1):
            a,r=divmod(n,3)
            cross=0
            for l in range(max(0,b-3+r),min(r,b)+1):
                cross+=comb(r,l)*comb(3-r,b-l)*g[a+1]**l*f[a+1]**(r-l)*g[a]**(b-l)*f[a]**(3-r-b+l)
            row[n]=cross+(3-r)*row[a]+r*row[a+1]
        rows.append(row)
    return rows

def main():
    F=table(23,5100)
    results=[]
    for p in range(5,24):
        f,g=F[p:p+2]
        j=3*p+1
        h1,h2=F[j:j+2]
        pairs=0
        explicit=0
        absorbed=0
        for s in range(p,64*p):
            f0,g0,f1,g1=f[s],g[s],f[s+1],g[s+1]
            xcap=(2*(p+1)*(s+p)-1)//(2*p-1)
            for x in range(s+2,xcap+1):
                pairs+=1
                d0=f1*f[x-1]-f0*f[x]
                d2=g1*g[x-1]-g0*g[x]
                d1=f1*g[x-1]+g1*f[x-1]-f0*g[x]-g0*f[x]
                for k,H,D,V,E,W in [(j,h1,d0,g,d1,f),(j+1,h2,d2,f,d1,g)]:
                    within=H[s+1]-H[s]+H[x-1]-H[x]
                    lower=within+D*V[s if D>=0 else x]+E*W[s if E>=0 else x]
                    if lower>=0: continue
                    for m in range(s,x+1):
                        explicit+=1
                        if within+D*V[m]+E*W[m]>=0:continue
                        absorbed+=1
                        if k==j:
                            cross=g[s]*f[m]*f[x]+f[s]*g[m]*f[x]+f[s]*f[m]*g[x]
                        else:
                            cross=f[s]*g[m]*g[x]+g[s]*f[m]*g[x]+g[s]*g[m]*f[x]
                        if H[s]+H[m]+H[x]+cross>H[s+m+x]:
                            raise ValueError((p,k,s,m,x))
        results.append((p,pairs,explicit,absorbed))
    print(json.dumps({'width_pairs':results,'total_extreme_pairs':sum(x[1] for x in results)}))
if __name__=='__main__':main()
