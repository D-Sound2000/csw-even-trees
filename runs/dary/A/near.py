def F(d,n,k,memo):
    if k==0:
        return 1
    if k>n:
        return 0
    if k==1:
        return n
    if k==2:
        return n*(n-1)//2
    if k==n:
        return 1
    if k<=n and n<=d:
        return choose(n,k)
    key=(n,k)
    if key not in memo:
        q,r=n//d,n%d
        memo[key]=score_group(d,[(q,d-r),(q+1,r)],k,memo)
    return memo[key]

def choose(n,k):
    res=1
    for i in range(1,min(k,n-k)+1):
        res=res*(n+1-i)//i
    return res

def score_group(d,groups,k,memo):
    p,q=k//d,k//d+1
    b=k%d
    if 2*b>d:
        p,q=q,p
        b=d-b
    ways=[1]+[0]*b
    within=0
    for x,m in groups:
        if m==0:
            continue
        within+=m*F(d,x,k,memo)
        lo=F(d,x,p,memo)
        hi=F(d,x,q,memo) if b else 0
        block=[choose(m,i)*lo**(m-i)*hi**i for i in range(min(m,b)+1)]
        nxt=[0]*(b+1)
        for i in range(len(block)):
            if block[i]:
                for j in range(b+1-i):
                    nxt[i+j]=nxt[i+j]+ways[j]*block[i]
        ways=nxt
    return within+ways[b]

def grouping(v):
    g={}
    for x in v:
        g[x]=g.get(x,0)+1
    return [(x,g[x]) for x in g]

def solve(data):
    d,p,b,s,mode=data
    k=d*p+b
    imax=p+1 if b else p
    memo={}
    limit=(imax*(s+p)*(d-1)-1)//(p*(d-1)-1)
    moves=range(2,limit-s+1) if mode==0 else sorted(set([2,3,p,limit-s-1,limit-s]))
    total=0
    drop=0
    first=[]
    joint=[]
    for h in moves:
        if h<2 or s+h>limit:
            continue
        x=s+h
        vectors=set()
        if mode==0 and d==3:
            for i in range(h+1):
                vectors.add((s,s+i,x))
        elif mode==0 and d==4:
            for i in range(h+1):
                for j in range(i,h+1):
                    vectors.add((s,s+i,s+j,x))
        else:
            for m in sorted(set([1,2,d//2,d-2,d-1])):
                if m>0 and m<d:
                    vectors.add(tuple([s]*m+[x]*(d-m)))
            for i in sorted(set([0,1,h//2,h-1,h])):
                vectors.add(tuple([s]+[s+i]*(d-2)+[x]))
        for v in vectors:
            n=sum(v)
            if n<k:
                continue
            before=score_group(d,grouping(v),k,memo)
            w=list(v)
            w[0]=s+1
            w[-1]=x-1
            after=score_group(d,grouping(w),k,memo)
            total+=1
            if after<before:
                drop+=1
                old_within=sum([F(d,z,k,memo) for z in v])
                cross=before-old_within
                balance=F(d,n,k,memo)
                allowance=balance-F(d,x,k,memo)-F(d,n-x,k,memo)
                hit=[d,k,n,list(v),before,after,balance,cross,allowance]
                if not first:
                    first=hit
                if allowance<cross and not joint:
                    joint=hit
    return {"tests":total,"drops":drop,"first":first,"joint":joint}
