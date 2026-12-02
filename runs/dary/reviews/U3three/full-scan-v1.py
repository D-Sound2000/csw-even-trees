"""Independent integer cell checker. Run in CPython, no external dependencies."""
import functools
from math import comb
from itertools import product
import json


def polynomial(parts):
    coeff = [1]
    for light, heavy in parts:
        coeff = [light * a + heavy * b for a, b in zip(coeff + [0], [0] + coeff)]
    return coeff


def profile(d):
    @functools.cache
    def count(j, n):
        if j == 0: return 1
        if n < j: return 0
        if j == 1: return n
        if n <= d: return comb(n, j)
        a,r = divmod(n,d)
        child = [a] * (d-r) + [a+1] * r
        t,c = divmod(j,d)
        return sum(count(j,m) for m in child) + polynomial([(count(t,m),count(t+1,m)) for m in child])[c]
    return count


def gap_scan():
    count_cells = 0
    for d in range(3,18):
        F = profile(d)
        for j in range(2,21):
            if not ((j < d and j <= 7) or (j >= d and d <= 10)): continue
            for n in range(max(d*(j-1),j+1), 2*j*j):
                left = F(j,n)*F(j+1,n+1) - F(j+1,n)*F(j,n+1)
                assert left >= 0 and (n < d*j-1 or (1<<j)*n*left >= F(j,n)*F(j+1,n)), (d,j,n)
                count_cells += 1
    return count_cells


def dense_scan():
    total = []
    for d, maxj in [(4,6),(5,3)]:
        count = profile(d); cells=0
        for j in range(1,maxj+1):
            for x in range(1,3*(j+1)+1):
                assert count(j,x-1)*count(j+1,x)>=count(j+1,x-1)*count(j,x)
                for s in range(x-1):
                    old=polynomial([(count(j,s),count(j+1,s)), (count(j,x),count(j+1,x))]); new=polynomial([(count(j,s+1),count(j+1,s+1)), (count(j,x-1),count(j+1,x-1))]); assert all(v>=u for u,v in zip(old,new)),(d,j,s,x)
                    cells+=1
        total.append(cells)
    return total


def terminal(d):
    Jmin=(24+d-1)//d; F=profile(d); h=max(d,6)
    rows=cells=0; categories=[0]*4
    for j in range(Jmin,d*Jmin):
        for s in range(j,24*(j+1)):
            rows+=1
            cap=((d-1)*(d*j+1)*(s+j+2)-1)//((d-1)*d*j-1)
            for x in range(s,cap+1):
                cells+=1
                if 2*(x+1)<=h*j: cat=0
                else:
                    assert s>j
                    gain=(d-1)*d*s
                    if F(j,s+1)*F(j+1,x)*gain*1000000>=F(j,s)*F(j+1,x+1)*(gain+1)*1000001: cat=1
                    else:
                        rn=1000001*F(j+1,x+1)*F(j,s); rd=1000000*F(j,x+1)*F(j+1,s)
                        if rn<=2*rd and x+1<=d*j: cat=2
                        else:
                            diff=d*s-2*(x+1); power=1+(d-1)*diff
                            assert rn<2*rd and diff>=0,(d,j,s,x)
                            v=s+1
                            kernel=sum(comb(power,b)*j**b*v**(3-b) for b in range(min(power,3)+1)); assert kernel*(2*rd-rn)>=4*rd*v**3,(d,j,s,x)
                            cat=3
                categories[cat]+=1
    return [rows,cells,categories]


def base(d):
    F=profile(d); h=max(d,6); Jmin=(24+d-1)//d
    cats=[0]*4; rows=0
    for p in range(3,d*Jmin):
        def f(i): return F(p,i)
        def g(i): return F(p+1,i)
        for s in range(p,24*p):
            rows+=1; y=(d-1)*s; mid=d//2; rem=d-1-mid
            bound=((d-1)*(p+1)*(s+p)-1)//((d-1)*p-1)
            fs,gs=f(s),g(s); fsp=f(s+1)
            for x in range(s+2,bound+1):
                if x<d*p and x<=(h*(p+1)+1)//2: cat=0
                elif fsp*g(x-1)*y>=fs*g(x)*(y+1): cat=1
                else:
                    den=rem*gs*f(x); num=den-mid*(g(x)*fs-gs*f(x)); a=(x+d-1)//d
                    if gs and num>=0 and (x<d*p or not f(a) or num * fs**(d-2)*gs>=den*f(a)**(d-2)*g(x-2)): cat=2
                    else:
                        pair=[(fs,gs),(f(x),g(x))]; pair_new=[(fsp,g(s+1)),(f(x-1),g(x-1))]
                        for marks in range(d-1):
                            mids=[pair[0]]*(d-2-marks)+[pair[1]]*marks
                            old=polynomial(pair+mids); new=polynomial(pair_new+mids)
                            for b in range(d):
                                k=d*p+b
                                within=F(k,x)-F(k,x-1)-F(k,s+1)+F(k,s)
                                assert (new[b]-old[b])*fs**marks>=within*f(x)**marks,(d,p,s,x,b,marks)
                        cat=3
                cats[cat]+=1
    return [rows,sum(cats),cats]

if __name__=='__main__':
    print(json.dumps({'tp':gap_scan(),'dense':dense_scan()}),flush=True)
    for d in range(4,12):
        print(json.dumps({'d':d,'base':base(d),'terminal':terminal(d)}),flush=True)
