def value(d, n, k, memo):
    if k == 0:
        return 1
    if k > n:
        return 0
    if k == 1:
        return n
    if k == n:
        return 1
    key = (n,k)
    if key in memo:
        return memo[key]
    a = n // d
    r = n % d
    part = [a] * (d-r) + [a+1] * r
    ans = score(d,part,k,memo)
    memo[key] = ans
    return ans

def score(d,part,k,memo):
    if k == 1:
        return sum(part)
    m = k // d
    b = k % d
    within = 0
    coeff = [1] + [0]*b
    for x in part:
        within += value(d,x,k,memo)
        u = value(d,x,m,memo)
        v = value(d,x,m+1,memo) if b else 0
        for j in range(b,0,-1):
            coeff[j] = coeff[j]*u + coeff[j-1]*v
        coeff[0] = coeff[0]*u
    return within + coeff[b]

def solve(data):
    d,q,lo,hi=data["d"],data["q"],data["low"],data["high"]
    mem={}
    count=[0]*9
    first=[None]*9
    for n in range(lo,hi+1):
        f=value(d,n,q,mem)
        g=value(d,n,q+1,mem)
        f1=value(d,n+1,q,mem)
        g1=value(d,n+1,q+1,mem)
        for b in range(3):
            h=value(d,n,3*q+b,mem)
            h1=value(d,n+1,3*q+b,mem)
            for w in range(3):
                a=h1*f**(2-w)*g**w
                z=h*f1**(2-w)*g1**w
                if a<z:
                    pos=3*b+w
                    count[pos]=count[pos]+1
                    if first[pos] is None:first[pos]=[n,a,z]
    return {"q":q,"lo":lo,"hi":hi,"fails":count,"first":first}
