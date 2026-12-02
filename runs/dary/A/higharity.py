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
    d,n,k=data
    ref=F(d,n,k,{})
    memo={}
    tested=set()
    wins=[]
    for width in sorted(set([2,3,d//2,d-2,d-1,d])):
        if width<2 or width>d or width>n:
            continue
        floor=n//width
        r=n%width
        for shift in sorted(set([0,1,2,d-1,d,floor//3,floor-1,floor])):
            base=[0]*(d-width)+[floor]*(width-r)+[floor+1]*r
            base[d-width]=base[d-width]-shift
            base[-1]=base[-1]+shift
            if min(base)<0 or max(base)==n:
                continue
            part=tuple(sorted(base))
            if part in tested:
                continue
            tested.add(part)
            groups={}
            for x in part:
                groups[x]=groups.get(x,0)+1
            score=score_group(d,[(x,groups[x]) for x in groups],k,memo)
            if score>ref:
                wins.append([list(part),score,ref])
    return {"d":d,"n":n,"k":k,"checks":len(tested),"wins":wins}
