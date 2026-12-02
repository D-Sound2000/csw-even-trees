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
    first=[None]*5
    fails=[0]*5
    for m in range(low,high+1):
        a,b,c=[value(d,m+i,p,memo) for i in [-1,0,1]]
        e,f,g=[value(d,m+i,p+1,memo) for i in [-1,0,1]]
        k0=b*b-a*c
        k1=2*b*f-a*g-e*c
        k2=f*f-e*g
        z=[b*k1-f*k0,f*k1-b*k2,b*g-c*f,k0,k1]
        for j in range(5):
            if z[j]<0:
                fails[j]=fails[j]+1
                if first[j] is None: first[j]=[m,z[j]]
    return {'p':p,'d':d,'low':low,'high':high,'fails':fails,'first':first}
