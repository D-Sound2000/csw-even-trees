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
    d,q,low,high=data["d"],data["q"],data["low"],data["high"]
    memo={}
    fails=[0]*d
    first=[None]*d
    for n in range(low,high+1):
        f=value(d,n,q,memo)
        g=value(d,n,q+1,memo)
        f1=value(d,n+1,q,memo)
        g1=value(d,n+1,q+1,memo)
        for b in range(d):
            h=value(d,n,d*q+b,memo)
            h1=value(d,n+1,d*q+b,memo)
            left=h1*f**(d-b)*g**b
            right=h*f1**(d-b)*g1**b
            if left<right:
                fails[b]=fails[b]+1
                if first[b] is None:first[b]=[n,left,right]
    return {"q":q,"range":[low,high],"fails":fails,"first":first}
