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
    d,q,low,high=data
    memo={}
    bad=[None]*3
    num=[0]*3
    best=None
    for m in range(low,high+1):
        a=value(d,m-1,q,memo)
        b=value(d,m,q,memo)
        c=value(d,m+1,q,memo)
        e=value(d,m-1,q+1,memo)
        f=value(d,m,q+1,memo)
        g=value(d,m+1,q+1,memo)
        k=b*b-a*c
        mix=2*b*f-a*g-e*c
        top=g*b-f*c
        bot=b*c
        comp=[bot-2*top,b*mix-f*k,16*top-bot]
        for j in range(3):
            if comp[j]<0:
                num[j]=num[j]+1
                if bad[j] is None:
                    bad[j]=[m,comp[j]]
        if best is None or top*best[1]>best[0]*bot:
            best=[top,bot,m]
    return {"job":data,"failures":num,"first":bad,"greatest":best}
