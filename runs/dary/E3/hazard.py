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
    q,lo,hi=data
    memo={}
    cells=0
    first=[None]*12
    counts=[0]*12
    best=[None]*12
    for n in range(lo,hi+1):
        f=value(3,n,q,memo)
        g=value(3,n,q+1,memo)
        F=value(3,n+1,q,memo)
        G=value(3,n+1,q+1,memo)
        for r in range(3):
            h=3*q+r
            if n<h:
                continue
            H=value(3,n+1,h,memo)
            U=H-value(3,n,h,memo)
            m=n//3
            X=value(3,m+1,q,memo)
            Y=X-value(3,m,q,memo)
            z=[U*F-2*(F-f)*H,H*f*f-(H-U)*F*F,U*F*G-((F-f)*G+(G-g)*F)*H,Y*F-2*(F-f)*X]
            for i in range(4):
                j=r*4+i
                if z[i]<0:
                    counts[j]=counts[j]+1
                    if first[j] is None:
                        first[j]=[n,z[i]]
                if i==0:
                    left=U*F
                    right=(F-f)*H
                    if right>0 and (best[j] is None or left*best[j][1]<right*best[j][0]):
                        best[j]=[left,right,n]
            cells+=1
    return {"job":data,"cells":cells,"negative":counts,"first":first,"least":best}
