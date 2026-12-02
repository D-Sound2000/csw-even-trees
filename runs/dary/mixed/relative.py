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
    d,p,low,high=data["d"],data["p"],data["low"],data["high"]
    memo={}
    counts=[0]*5
    first=[None]*5
    for s in range(low,high+1):
        f=value(d,s,p,memo)
        g=value(d,s,p+1,memo)
        f1=value(d,s+1,p,memo)
        g1=value(d,s+1,p+1,memo)
        if s>p and g1*f*(s-p)>g*f1*(s+1-p):
            counts[0]=counts[0]+1
            if first[0] is None:first[0]=[s]
        for b in [1,2]:
            k=3*p+b
            x=(2*(p+1)*(s+p)-1)//(2*p-1)
            if x>=k and x>=s+2:
                fx=value(d,x-1,p,memo)
                gx=value(d,x-1,p+1,memo)
                # w(x-1)<=2w(s), normalized comparison at largest near x
                if gx*f>2*g*fx:
                    counts[b]=counts[b]+1
                    if first[b] is None:first[b]=[s,x,gx*f,2*g*fx]
                # direct condition in exact near/far gain: if crossing low -> absorb; if not, ratio needed
                if gx*f>2*g*fx and x>=k+2:
                    counts[2+b]=counts[2+b]+1
                    if first[2+b] is None:first[2+b]=[s,x]
    return {"d":d,"p":p,"low":low,"high":high,"counts":counts,"first":first}
