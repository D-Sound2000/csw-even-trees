def pick(a,b,c):
    if b<0 or b>a:
        return 0
    return c[a][b]

def value(d,n,k,c,memo):
    if k==0:
        return 1
    if k==1:
        return n
    if k>n:
        return 0
    if k==n:
        return 1
    if n<=d:
        return c[n][k]
    key=(n,k)
    if key in memo:
        return memo[key]
    q=n//d
    r=n%d
    a=k//d
    b=k%d
    fl=value(d,q,a,c,memo)
    fh=value(d,q+1,a,c,memo)
    cross=0
    if b==0:
        cross=fl**(d-r)*fh**r
    else:
        gl=value(d,q,a+1,c,memo)
        gh=value(d,q+1,a+1,c,memo)
        for j in range(max(0,b-r),min(d-r,b)+1):
            cross+=c[d-r][j]*c[r][b-j]*fl**(d-r-j)*gl**j*fh**(r-b+j)*gh**(b-j)
    total=cross+(d-r)*value(d,q,k,c,memo)+r*value(d,q+1,k,c,memo)
    memo[key]=total
    return total

def all_coeff(factors):
    coeff=[1]
    for u,v in factors:
        nxt=[0]*(len(coeff)+1)
        for i in range(len(coeff)):
            nxt[i]=nxt[i]+coeff[i]*u
            nxt[i+1]=nxt[i+1]+coeff[i]*v
        coeff=nxt
    return coeff

def term(h,i):
    if i<0 or i>=len(h):
        return 0
    return h[i]

def solve(data):
    d,p,ranges=data
    choose=[]
    for a in range(d+1):
        row=[1]
        for b in range(1,a+1):
            row.append(row[-1]*(a-b+1)//b)
        choose.append(row)
    memo={}
    stop=0
    for item in ranges:
        stop=max(stop,item[2])
    f=[value(d,t,p,choose,memo) for t in range(stop+1)]
    g=[value(d,t,p+1,choose,memo) for t in range(stop+1)]
    extremes=0
    explicit=0
    fall=0
    for s,a,b in ranges:
        for x in range(a,b+1):
            extremes+=1
            old=all_coeff([[f[s],g[s]],[f[x],g[x]]])
            new=all_coeff([[f[s+1],g[s+1]],[f[x-1],g[x-1]]])
            gain=[new[i]-old[i] for i in range(3)]
            cost=[value(d,x,d*p+i,choose,memo)-value(d,x-1,d*p+i,choose,memo)-value(d,s+1,d*p+i,choose,memo)+value(d,s,d*p+i,choose,memo) for i in range(d)]
            ok=True
            for j in range(d-1):
                mid=all_coeff([[f[x],g[x]]]*j+[[f[s],g[s]]]*(d-2-j))
                for i in range(d):
                    credit=sum([gain[h]*term(mid,i-h) for h in range(3)])
                    if credit*f[s]**j<cost[i]*f[x]**j:
                        ok=False
            if ok:
                continue
            if d!=4:
                return ['undischarged',d,p,s,x]
            for m in range(s,x+1):
                for l in range(m,x+1):
                    mid=all_coeff([[f[m],g[m]],[f[l],g[l]]])
                    for i in range(d):
                        credit=sum([gain[h]*term(mid,i-h) for h in range(3)])
                        explicit+=1
                        if credit<cost[i]:
                            fall+=1
                            k=d*p+i
                            score=sum([value(d,v,k,choose,memo) for v in [s,m,l,x]])
                            score+=sum([old[h]*term(mid,i-h) for h in range(3)])
                            if score>value(d,s+m+l+x,k,choose,memo):
                                return ['witness',d,p,s,m,l,x,i]
    return [d,p,extremes,explicit,fall]
