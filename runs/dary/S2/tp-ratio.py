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
    j,lo,hi=data
    cache={}
    for n in range(lo,hi+1):
        f=value(3,n,j,cache)
        g=value(3,n,j+1,cache)
        ff=value(3,n+1,j,cache)
        gg=value(3,n+1,j+1,cache)
        reserve=2**j*n*(f*gg-g*ff)-(f*g if n>=3*j-1 else 0)
        if f<=0 or g<=0 or reserve<0:
            return ['fail',j,n,reserve]
    return [j,lo,hi,hi+1-lo]
