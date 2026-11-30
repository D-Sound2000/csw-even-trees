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
    d,p,lo,hi=data
    memo={}
    high=[0,1,None]
    first=None
    for n in range(lo,hi+1):
        f=value(d,n,p,memo)
        ff=value(d,n+1,p,memo)
        g=value(d,n,p+1,memo)
        gg=value(d,n+1,p+1,memo)
        num=f*gg-g*ff
        den=f*f
        if num*high[1]>high[0]*den:
            high=[num,den,n]
        if num>den and first==None:
            first=n
    return [first,high[2],1000000*high[0]//high[1]]
