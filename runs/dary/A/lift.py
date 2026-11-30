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

def solve(data):
    d,js,ts,full=data
    memo={}
    failures=[]
    wrong_id=[]
    checks=0
    zero_lc=0
    high=[-1,0,0]
    for j in js:
        for t in ts:
            if t<j or t<2:
                continue
            x,y,z=F(d,t-1,j,memo),F(d,t,j,memo),F(d,t+1,j,memo)
            L=y*y-x*z
            k=d*j
            curv=F(d,t+1,k,memo)+F(d,t-1,k,memo)-2*F(d,t,k,memo)
            allowance=y**(d-2)*L
            diff=curv-allowance
            checks+=1
            if L==0:
                zero_lc+=1
            if L<0 or curv<0 or diff>0:
                failures.append([j,t,L,curv,allowance,diff])
                break
            if full:
                direct=score_group(d,[(t-1,1),(t+1,1),(t,d-2)],k,memo)-F(d,d*t,k,memo)
                if diff!=direct:
                    wrong_id.append([j,t,diff,direct])
            if allowance>0:
                milli=1000*curv//allowance
                if milli>high[0]:
                    high=[milli,j,t]
    return {"d":d,"count":checks,"failures":failures,"incorrect_identity":wrong_id,"zero_lc":zero_lc,"max_permille_j_t":high}
