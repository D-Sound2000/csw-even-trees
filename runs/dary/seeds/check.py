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
    d,p,lo,hi=data["d"],data["p"],data["lo"],data["hi"]
    mem={}
    for m in range(lo,hi+1):
        v=value(d,m,p,mem)
        l=value(d,m-1,p,mem)
        h=value(d,m+1,p,mem)
        K=v*v-l*h
        a,b=m//d,m%d
        F=value(d,a,p,mem)
        if b:
            M=F**(d-b-1)*value(d,a+1,p,mem)**(b-1)
        else:
            M=F**(d-2)
        W=value(d,m+1,d*p,mem)-2*value(d,m,d*p,mem)+value(d,m-1,d*p,mem)
        if K<0 or M*K<W or v**(d-2)*K<2*W:
            return {"fail":[m,K,M,W,v],"lo":lo,"hi":hi}
    return {"d":d,"p":p,"lo":lo,"hi":hi,"ok":True}
