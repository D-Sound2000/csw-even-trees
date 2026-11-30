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
    p,s=data
    stop=(2*(p+1)*(s+p)-1)//(2*p-1)
    cache={}
    f=[value(3,n,p,cache) for n in range(stop+2)]
    g=[value(3,n,p+1,cache) for n in range(stop+2)]
    F=[value(3,n,3*p+1,cache) for n in range(stop+2)]
    G=[value(3,n,3*p+2,cache) for n in range(stop+2)]
    pairs=0
    checks=0
    for x in range(s+2,stop+1):
        u=f[s+1]*f[x-1]-f[s]*f[x]
        v=f[s+1]*g[x-1]+g[s+1]*f[x-1]-f[s]*g[x]-g[s]*f[x]
        w=g[s+1]*g[x-1]-g[s]*g[x]
        loss1=F[x]-F[x-1]-F[s+1]+F[s]
        loss2=G[x]-G[x-1]-G[s+1]+G[s]
        for m in range(s,x+1):
            if f[m]*v+g[m]*u<loss1 or g[m]*v+f[m]*w<loss2:
                return ['fail',p,s,m,x,f[m]*v+g[m]*u-loss1,g[m]*v+f[m]*w-loss2]
            checks+=2
        pairs+=1
    return [p,s,stop,pairs,checks]
