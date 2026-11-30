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

def new_score(d,k,columns,memo,cache):
    if k==1:
        return sum([sum(x) for x in columns])
    u=k//d
    b=k%d
    coeff=[1]+[0]*b
    internal=0
    for col in columns:
        x=tuple(sorted(col))
        for w in [u,u+1,k]:
            if (x,w) not in cache:
                if w==0:
                    res=1
                elif w>sum(col):
                    res=0
                else:
                    res=score(d,col,w,memo)
                cache[(x,w)]=res
        internal+=cache[(x,k)]
        for j in range(b,0,-1):
            coeff[j]=coeff[j]*cache[(x,u)]+coeff[j-1]*cache[(x,u+1)]
        coeff[0]=coeff[0]*cache[(x,u)]
    return internal+coeff[b]

def scatter(d,part):
    cols=[[] for i in range(d)]
    offset=0
    for x in part:
        q,r=x//d,x%d
        for i in range(d):
            cols[i].append(q+(1 if (i-offset)%d<r else 0))
        offset=(offset+r)%d
    return cols

def solve(data):
    d,n=data["d"],data["n"]
    memo={}
    vectors=[]
    partitions(d,n,0,[],vectors)
    bad=[]
    tests=0
    for v in vectors:
        if v[-1]==n or v[-1]-v[0]<=1:
            continue
        cols=scatter(d,v)
        cache={}
        for k in range(data["lo"],data["hi"]+1):
            before=score(d,v,k,memo)
            after=new_score(d,k,cols,memo,cache)
            tests+=1
            if after<before:
                bad.append([v,k,cols,before,after])
                if len(bad)==3:
                    return {"bad":bad,"tests":tests,"complete":False}
    return {"bad":bad,"tests":tests,"complete":True}
