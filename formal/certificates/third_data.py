"""Compute the candidate interval records for the bounded third target block."""
import math
from functools import cache
from make_low import calc, children


@cache
def profile(d,k,n):
    return calc(d,k,n,[profile(*q) for q in children(d,k,n)])


def static_weight(d,s,b):
    if b<0 or b>d-2:
        return 0
    return math.comb(d-2,b)*profile(d,2,s)**(d-2-b)*profile(d,3,s)**b


def difference(d,s,x):
    pair=lambda a,t: (profile(d,2,a)*profile(d,2,t),
        profile(d,2,a)*profile(d,3,t)+profile(d,3,a)*profile(d,2,t),
        profile(d,3,a)*profile(d,3,t))
    return tuple(a-b for a,b in zip(pair(s+1,x-1),pair(s,x)))


def rows():
    for d in range(4,61):
        for s in range(2,30):
            start=max(d+1,s+2)
            end=2*s+3
            differences={x:difference(d,s,x) for x in range(start,end+1)}
            if any(min(v)<0 for v in differences.values()):
                raise ValueError((d,s,"negative pair coordinate"))
            w=[static_weight(d,s,b) for b in range(-2,d+1)]
            while start<=end:
                for hi in range(end,start-1,-1):
                    h=tuple(min(differences[x][i] for x in range(start,hi+1)) for i in range(3))
                    bmax=min(d,max(0,hi-2*d))
                    if all(profile(d,2*d+b,s)+profile(d,2*d+b,hi) <=
                           profile(d,2*d+b,s+1)+profile(d,2*d+b,hi-1)+sum(h[i]*w[2+b-i] for i in range(3))
                           for b in range(1,bmax+1)):
                        yield d,s,start,hi,h,bmax
                        start=hi+1
                        break
                else:
                    raise ValueError((d,s,start,"singleton unpaid"))


if __name__=="__main__":
    bounds=list(rows())
    print(dict(groups=len(bounds),pairs=sum(1+hi-lo for _,_,lo,hi,_,_ in bounds),
               residue_endpoints=sum(b for *_,b in bounds), point_checks=sum((hi-lo+1)*b for _,_,lo,hi,_,b in bounds)))
