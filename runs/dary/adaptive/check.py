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


def pair_bounds(p,k,s,A,B,memo):
    # A<=x<=B, and s<=middle<=x. Bound signed differences before multiplying
    # by a middle-branch count. Nondecreasing first differences are essential.
    f=value(3,s,p,memo)
    g=value(3,s,p+1,memo)
    u=value(3,s+1,p,memo)-f
    v=value(3,s+1,p+1,memo)-g
    lx=value(3,A-1,p,memo)
    ly=value(3,A-1,p+1,memo)
    ux=value(3,B,p,memo)-value(3,B-1,p,memo)
    uy=value(3,B,p+1,memo)-value(3,B-1,p+1,memo)
    lower=[u*lx-f*ux,u*ly+v*lx-f*uy-g*ux,v*ly-g*uy]
    within=value(3,s+1,k,memo)-value(3,s,k,memo)-value(3,B,k,memo)+value(3,B-1,k,memo)
    b=k%3
    if b==0:
        return lower[0]>=0 and f*lower[0]+within>=0
    if b==1:
        return min(lower[0],lower[1])>=0 and g*lower[0]+f*lower[1]+within>=0
    return min(lower[1],lower[2])>=0 and g*lower[1]+f*lower[2]+within>=0

def solve(data):
    k,begin,end=data["k"],data["lo"],data["hi"]
    p,b=k//3,k%3
    top=p+1 if b else p
    pairs=0
    blocks=0
    attempts=0
    exact=0
    for s in range(begin,end+1):
        xmax=(2*top*(s+p)-1)//(2*p-1)
        memo={}
        work=[[s+2,xmax]] if xmax>=s+2 else []
        index=0
        while index<len(work):
            A,B=work[index]
            index+=1
            attempts+=1
            if pair_bounds(p,k,s,A,B,memo):
                pairs+=B-A+1
                blocks+=1
                exact+=1 if A==B else 0
            elif A==B:
                return {"inconclusive_pair":[k,s,A]}
            else:
                mid=(A+B)//2
                work.append([A,mid])
                work.append([mid+1,B])
    return {"k":k,"lo":begin,"hi":end,"pairs":pairs,"certified_intervals":blocks,"tested_intervals":attempts,"singleton_intervals":exact}
