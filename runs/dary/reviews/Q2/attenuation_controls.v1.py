"""Exact boundary checks for the structural attenuation argument, all residues."""
from finite_direct import counts,assignments
from fractions import Fraction
from math import prod
import json

js=(48,49,50,51,143,144)
size=3*(max(js)+1)+6
f=counts(size,max(js)+1)
checks=[]
for j in js:
    v,a=divmod(j,3)
    nzero=npos=nratio=0
    for N in range(j+1,3*j+7):
        q,r=divmod(N,3)
        parts=[q]*(3-r)+[q+1]*r
        c=[]
        for w in (j,j+1):
            crossing=sum(prod(f[i][x] for i,x in zip(widths,parts)) for widths in assignments(w))
            inside=sum(f[w][x] for x in parts)
            assert crossing+inside==f[w][N] and crossing>0
            if inside:
                npos+=1
            else:
                nzero+=1
            assert (3**(w-3)-3)*inside<=24*crossing,(w,N)
            c.append(crossing)
        # Child support can begin with zero denominators; only use ratio where all defined.
        if min(f[v][x] for x in parts)>0:
            ratios=[Fraction(f[v+1][x],f[v][x]) for x in parts]
            actual=Fraction(c[1]*(a+1),c[0]*(3-a))
            assert min(ratios)<=actual<=max(ratios),(j,N,parts)
            nratio+=1
    checks.append([j,nzero,npos,nratio])
print(json.dumps({'width_within_zero_within_positive_ratio_tests':checks}))
