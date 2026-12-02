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

def add_part(v,parts):
    v=tuple(sorted(v))
    if v[0]>=0 and v[-1]<sum(v):
        parts.add(v)

def solve(data):
    d,n,ks=data
    parts=set()
    for width in range(2,d+1):
        q,r=n//width,n%width
        v=[0]*(d-width)+[q]*(width-r)+[q+1]*r
        add_part(v,parts)
        for delta in [1,2,d-1,q//2,max(0,q-1),q]:
            w=v[:]
            w[d-width]=w[d-width]-delta
            w[-1]=w[-1]+delta
            add_part(w,parts)
        for cap in [1,2,d-1,d,d+1,q]:
            add_part([0]*(d-width)+[cap]*(width-1)+[n-(width-1)*cap],parts)
    memo={}
    wins=[]
    tests=0
    for k in ks:
        ref=value(d,n,k,memo)
        for v in parts:
            ans=score(d,v,k,memo)
            if ans>ref:
                wins.append([k,list(v),ans,ref])
            tests+=1
    return {"d":d,"n":n,"ks":ks,"partitions":len(parts),"checks":tests,"wins":wins}
