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

def signed(d,p,s,b,f,g):
    if b<s+2:
        return True
    if g[s]==0:
        return False
    u=d//2
    v=d-1-u
    dn=v*g[s]*f[b]
    nm=dn-u*(g[b]*f[s]-g[s]*f[b])
    if nm<0:
        return False
    if b<d*p or f[(b+d-1)//d]==0:
        return True
    cap=(b+d-1)//d
    return nm*f[s]**(d-2)*g[s]>=dn*f[cap]**(d-2)*g[b-2]

def solve(data):
    d,p,lo,hi=data
    choose=[]
    for a in range(d+1):
        row=[1]
        for b in range(1,a+1):
            row.append(row[-1]*(a-b+1)//b)
        choose.append(row)
    stop=((d-1)*(p+1)*(hi+p)-1)//((d-1)*p-1)
    memo={}
    f=[value(d,n,p,choose,memo) for n in range(stop+2)]
    g=[value(d,n,p+1,choose,memo) for n in range(stop+2)]
    bad=[]
    dense=min(d*p-1,(max(d,6)*(p+1)+1)//2)
    total=0
    done=[0,0,0]
    for s in range(lo,hi+1):
        end=((d-1)*(p+1)*(s+p)-1)//((d-1)*p-1)
        total+=max(0,end-s-1)
        lower=max(s+2,dense+1)
        done[0]=done[0]+max(0,min(dense,end)-s-1)
        if lower>end:
            continue
        y=(d-1)*s
        left=lower
        right=end+1
        while left<right:
            m=(left+right)//2
            if f[s+1]*g[m-1]*y>=f[s]*g[m]*(y+1):
                right=m
            else:
                left=m+1
        done[1]=done[1]+end-left+1
        end=left-1
        if end<lower:
            continue
        if signed(d,p,s,end,f,g):
            done[2]=done[2]+end-lower+1
            continue
        left=lower
        right=end+1
        while left<right:
            m=(left+right)//2
            if signed(d,p,s,m,f,g):
                left=m+1
            else:
                right=m
        done[2]=done[2]+left-lower
        bad.append([s,left,end])
    return [d,p,lo,hi,total,done,bad]
