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
    j,bs,lo,hi=data['j'],data['bs'],data['lo'],data['hi']
    memo={}
    for m in range(lo,hi+1):
        f,g=[value(3,m,i,memo) for i in [j,j+1]]
        a,e=[value(3,m-1,i,memo) for i in [j,j+1]]
        c,h=[value(3,m+1,i,memo) for i in [j,j+1]]
        K=[f*f-a*c,2*f*g-a*h-e*c,g*g-e*h]
        if min(K)<0: return {'Kfail':[m,j,K]}
        z=(m+1)//3
        k0=value(3,z,j,memo)
        k1=value(3,z,j+1,memo)
        coeff=[k0*K[0],k0*K[1]+k1*K[0],k0*K[2]+k1*K[1],k1*K[2]]
        for b in bs:
            k=3*j+b
            parent=value(3,m+1,k,memo)-2*value(3,m,k,memo)+value(3,m-1,k,memo)
            if coeff[b]<parent:return {'Mfail':[j,b,m,coeff[b],parent]}
    return {'j':j,'bs':bs,'lo':lo,'hi':hi,'ok':True}
