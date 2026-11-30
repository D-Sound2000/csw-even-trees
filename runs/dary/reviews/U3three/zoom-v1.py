from fractions import Fraction
from pathlib import Path
import runpy
from math import comb
import json
profile=runpy.run_path(str(Path(__file__).with_name('full-scan-v1.py')))['profile']

def check_zoom():
    tests=0; endpoints=0
    for d in (4,5,7,11,12):
        F=profile(d)
        j=(24+d-1)//d if d<=11 else 1
        error=Fraction(1000001,1000000) if d<=11 else Fraction(10001,10000)
        def rate(i,m): return Fraction(F(i,m+1),F(i,m))
        def weight(i,m): return Fraction(F(i+1,m),F(i,m))
        for h in range(1,(4 if d<=7 else 3)):
            scale=d**h
            for digit in (0,1,scale-1):
                p=scale*j+digit
                for shift in (-1,0,1,scale-1):
                    s=scale*(j+2)*d+shift; x=s+2+scale
                    S=s//scale; X=(x-1)//scale
                    assert weight(p,x)/weight(p,s)<=error*weight(j,X+1)/weight(j,S),(d,p,s,x)
                    for a in (p,p+1):
                        for b in (p,p+1):
                            assert rate(a,s)/rate(b,x-1)*error>=rate(j,S)/rate(j+1,X),(d,p,s,x,a,b)
                            endpoints+=1
                    tests+=1
    return [tests,endpoints]

def ternary_normalized():
    F=profile(3); cells=0; rows=0
    for j in range(8,24):
        for s in range(j,13*(j+1)+1):
            rows+=1
            xmax=(2*(3*j+1)*(s+j+2)-1)//(6*j-1)
            for x in range(s,xmax+1):
                cells+=1
                if 2*(x+1)<=5*j: continue
                assert s>j
                if F(j,s+1)*F(j+1,x)*1000000*6*s>=1000001*(6*s+1)*F(j,s)*F(j+1,x+1): continue
                rd=1000000*F(j,x+1)*F(j+1,s); rn=1000001*F(j+1,x+1)*F(j,s)
                if rn<=2*rd and x+1<=3*j: continue
                width=6*s-4*(x+1); power=width+2; v=s+1
                assert width>=0 and rn<2*rd
                kernel=sum(comb(power,b)*j**b*v**(3-b) for b in range(4) if b<=power)
                assert kernel*(2*rd-rn)>=4*rd*v**3,(j,s,x)
    return [rows,cells]

if __name__=='__main__':
    print(json.dumps({'ternary_normalized':ternary_normalized()}),flush=True)
    print(json.dumps({'zoom':check_zoom()}),flush=True)
