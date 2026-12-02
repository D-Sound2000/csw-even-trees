def value(n,k,memo):
    if k==0: return 1
    if k==1: return n
    if k>n: return 0
    if k==n: return 1
    key=(n,k)
    if key in memo: return memo[key]
    p=k//3
    b=k%3
    s=n//3
    r=n%3
    a=[s]*(3-r)+[s+1]*r
    parts=0
    f=[]
    g=[]
    for i in a:
        parts+=value(i,k,memo)
        f.append(value(i,p,memo))
        if b: g.append(value(i,p+1,memo))
    if b==0: cross=f[0]*f[1]*f[2]
    elif b==1: cross=g[0]*f[1]*f[2]+f[0]*g[1]*f[2]+f[0]*f[1]*g[2]
    else: cross=f[0]*g[1]*g[2]+g[0]*f[1]*g[2]+g[0]*g[1]*f[2]
    memo[key]=parts+cross
    return memo[key]

def solve(data):
    p,lo,hi=data
    k=3*p
    memo={}
    pairs=0
    subsets=0
    blocks=0
    absorbed=0
    for s in range(lo,hi+1):
        f=value(s,p,memo)
        g=value(s,p+1,memo)
        du=value(s+1,p,memo)-f
        dv=value(s+1,p+1,memo)-g
        vk1=value(s+1,k+1,memo)-value(s,k+1,memo)
        vk2=value(s+1,k+2,memo)-value(s,k+2,memo)
        xmax=(2*(p+1)*(s+p)-1)//(2*p-1)
        work=[[s+2,xmax]]
        i=0
        while i<len(work):
            a,b=work[i]
            i+=1
            if a>b: continue
            fa=value(a-1,p,memo)
            ga=value(a-1,p+1,memo)
            fb=value(b,p,memo)
            gb=value(b,p+1,memo)
            fu=fb-value(b-1,p,memo)
            gu=gb-value(b-1,p+1,memo)
            lf=du*fa-f*fu
            lm=du*ga+dv*fa-g*fu-f*gu
            lg=dv*ga-g*gu
            wh1=vk1-value(b,k+1,memo)+value(b-1,k+1,memo)
            wh2=vk2-value(b,k+2,memo)+value(b-1,k+2,memo)
            low1=wh1+(g if lf>=0 else gb)*lf+(f if lm>=0 else fb)*lm
            low2=wh2+(f if lg>=0 else fb)*lg+(g if lm>=0 else gb)*lm
            if min(low1,low2)>=0:
                blocks+=1
                pairs+=b-a+1
            elif a<b:
                mid=(a+b)//2
                work.append([a,mid])
                work.append([mid+1,b])
            else:
                for m in range(s,b+1):
                    fm=value(m,p,memo)
                    gm=value(m,p+1,memo)
                    for v in [1,2]:
                        change=(wh1+gm*lf+fm*lm) if v==1 else (wh2+fm*lg+gm*lm)
                        if change<0:
                            jk=k+v
                            inside=value(s,jk,memo)+value(m,jk,memo)+value(b,jk,memo)
                            cross=(g*fm*fb+f*gm*fb+f*fm*gb) if v==1 else (f*gm*gb+g*fm*gb+g*gm*fb)
                            if inside+cross>value(s+m+b,jk,memo):
                                return ["witness",p,s,m,b,v]
                            absorbed+=1
                        subsets+=1
                pairs+=1
    return [p,lo,hi,pairs,blocks,subsets,absorbed]
