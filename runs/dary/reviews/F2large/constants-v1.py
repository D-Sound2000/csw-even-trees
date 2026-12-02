def plus(a,b):
    return [a[0]*b[1]+a[1]*b[0],a[1]*b[1]]


def times(a,b):
    return [a[0]*b[0],a[1]*b[1]]


def below(a,b):
    return a[0]*b[1]<a[1]*b[0]


def solve(data):
    if type(data) is not list or len(data)!=1 or type(data[0]) is not int or data[0]!=16384:
        return ["invalid"]
    d=data[0]
    # Absolute constants use worst p=5 or weaker p>=3 and d>=16384.
    first=plus([1001,3000],[1001,509000])
    remaining=times([61,5090],[302,100])
    term=plus([1,1000],times(plus(first,remaining),[509**2,509**2-1]))
    # d! >= d(d-1)(d-2)(d-3) on first block. Tail <=128/d^2 for d>=4.
    err=plus([32*(d+1),(d-1)*(d-2)*(d-3)],[128,d**2])
    return [d,below(term,[39,100]),below(err,[1,1000]),
        below([2*(d-1),d-6],[202,100]),
        below([1000*d*5,1000*(5*(d-1)-1)],[1001,1000]),
        below([1334*511,1000*510],[134,100]),
        below(plus([134,100],plus([134,100*d],[1,510*5])),[135,100]),
        2*(128*4**3+3)<=d*2,2*(128*5**3+4)<=d*3]
