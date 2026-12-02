from fractions import Fraction as Q
from math import comb, factorial
from recompute_v1 import make_value, profiles, multiply
import json


def grouped_coverage(d):
    first=(24+d-1)//d
    total=[0]*4
    for j in range(first,d*first):
        p=d*j
        stop=lambda s:((d-1)*(p+1)*(s+j+2)-1)//((d-1)*p-1)
        _,f,g=profiles(d,j,stop(24*(j+1))+2)
        for s in range(j,24*(j+1)):
            rest=[]
            y=(d-1)*d*s
            for x in range(s,stop(s)+1):
                if 2*(x+1)<=max(d,6)*j: total[0]+=1
                elif 10**6*y*f[s+1]*g[x]>=(10**6+1)*(y+1)*f[s]*g[x+1]: total[1]+=1
                else: rest.append(x)
            if not rest: continue
            x=max(rest)
            assert s>j
            a=(10**6+1)*g[x+1]*f[s]
            b=10**6*f[x+1]*g[s]
            if a<=2*b and x+1<=d*j:
                total[2]+=len(rest)
            else:
                D=1+(d-1)*(d*s-2*(x+1))
                assert D>=1 and a<2*b
                budget=sum(comb(D,i)*j**i*(s+1)**(3-i) for i in range(min(D,3)+1))
                assert (2*b-a)*budget>=4*b*(s+1)**3
                total[3]+=len(rest)
    return total


def local(d):
    value=make_value(d)
    totals=[0,0]
    for j in range(1,2*d+2):
        for m in range(1,121):
            triple=[(value(j,n),value(j+1,n)) for n in [m-1,m,m+1]]
            lhs=multiply([triple[1]]*2)
            rhs=multiply([triple[0],triple[2]])
            K=[u-v for u,v in zip(lhs,rhs)]
            assert min(K)>=0,(d,j,m,K)
            q,r=divmod(m,d)
            slots=[q]*(d-2) if not r else [q]*(d-r-1)+[q+1]*(r-1)
            M=multiply((value(j,a),value(j+1,a)) for a in slots)
            for b in range(d+1):
                credit=sum(M[b-u]*K[u] for u in range(3) if 0<=b-u<len(M))
                k=d*j+b
                cost=value(k,m+1)-2*value(k,m)+value(k,m-1)
                assert 0<=cost<=credit,(d,j,m,b,cost,credit)
            totals[int(r==0)]+=1
    return totals


def constants():
    assert 0<Q(64*7*4,3*4**17)<Q(1,1000001)
    assert 0<Q(64*11*8,7*8**13)<Q(1,1000001)
    assert Q(1,10**6)+(Q(1,16)+Q(3,8*24)+Q(17,16*24)+Q(17*32,16*576)+Q(25,8*24)+Q(25,8*576))/(1-Q(1,576))<Q(33,100)
    for p in (3,32):
        assert (Q(3,2*p)+Q(3,24)+Q(3*p,2*576))/(1-Q(1,576))<Q(64,100)
    x=Q(64,100)
    assert sum(x**i/factorial(i) for i in range(5))+x**5/(factorial(5)*(1-x/6))<Q(19,10)
    assert Q(576,257)**6>19*Q(73,46)**4
    assert Q(576,257)**2>Q(73,46)
    d=12
    assert 32*d*(Q(d+1,factorial(d))+2*Q(1,d**(d+1))/(1-Q(1,d)))<Q(1,50000)
    E=Q(10001,10000)
    assert E*Q(33,20)*(1+Q(4,110))/(1-Q(1,12))<Q(19,10)
    assert E*(Q(21,20)*17+2)/11<Q(19,10)
    assert E*(Q(21,20)*14-1)/8<Q(19,10)
    assert E*Q(143,131)*(Q(6,5)*6+Q(1,120))/4<Q(197,100)
    assert Q(85,132)>Q(3,5)
    assert 2**27>4/(2-Q(197,100))
    assert 34**2-4*15*24==-284


if __name__=='__main__':
    constants()
    grouped=[grouped_coverage(d) for d in range(4,12)]
    print(json.dumps({'grouped_assignment':[sum(t[i] for t in grouped) for i in range(4)],'rational_constants':'pass'}),flush=True)
    for d in range(4,16):
        print(json.dumps({'arity':d,'local_noncarries_carries':local(d)}),flush=True)
