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
    j=data['j']
    ranges=[[j,4*j//3],[j,3*j//2],[j,5*j//3],[3*j-3,4*j],[4*j,5*j]]
    vals=[]
    for region in ranges:
        low,hi=region
        memo={}
        lo=None
        more=None
        for t in range(max(j,low),hi+1):
            a=value(3,t+1,j,memo)
            b=value(3,t,j,memo)
            if lo is None or a*lo[1]<b*lo[0]:lo=[a,b,t]
            if more is None or a*more[1]>b*more[0]:more=[a,b,t]
        vals.append([lo,more])
    return {'j':j,'v':vals}
