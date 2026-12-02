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

def partitions(parts,n,low,prefix,out):
    if parts == 1:
        if n >= low:
            out.append(prefix+[n])
        return
    for a in range(low,n//parts+1):
        partitions(parts-1,n-a,a,prefix+[a],out)

def solve(data):
    d,lo,hi,slo,shi=data
    memo={}
    lc=[]
    tp=[]
    mix=[]
    seen=0
    for j in range(slo,shi+1):
        for n in range(max(lo,j+1),hi+1):
            left=value(d,n-1,j,memo)
            mid=value(d,n,j,memo)
            right=value(d,n+1,j,memo)
            l2=value(d,n-1,j+1,memo)
            m2=value(d,n,j+1,memo)
            r2=value(d,n+1,j+1,memo)
            seen+=1
            if mid*mid<left*right and len(lc)<3:
                lc.append([j,n,left,mid,right])
            if mid*r2<m2*right and len(tp)<3:
                tp.append([j,n,mid,r2,m2,right])
            if 2*mid*m2<left*r2+l2*right and len(mix)<3:
                mix.append([j,n,left,mid,right,l2,m2,r2])
    return {"logconcavity_fails":lc,"tp2_fails":tp,"mixed_fails":mix,"cells":seen}
