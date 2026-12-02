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
    low,high,den=data
    memo={}
    least=None
    vals=[]
    for n in range(low,high+1):
        f=value(3,n,3,memo)
        g=value(3,n,4,memo)
        ff=value(3,n+1,3,memo)
        gg=value(3,n+1,4,memo)
        u=gg*f-g*ff
        v=f*ff
        if least is None or u*least[1]<least[0]*v:
            least=[u,v,n]
        vals.append([n,f,g,ff,gg,den*u-v])
    return {"least":least,"rows":vals,"bad":len([v for v in vals if v[-1]<0])}
