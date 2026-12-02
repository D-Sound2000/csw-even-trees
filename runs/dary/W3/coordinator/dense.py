def choose(n,k):
    if k<0 or k>n: return 0
    v=1
    for i in range(1,min(k,n-k)+1):
        v=v*(n+1-i)//i
    return v

def value(d,n,k,mem):
    if k==0: return 1
    if k==1: return n
    if n<k: return 0
    if n==k: return 1
    key=(n,k)
    if key in mem: return mem[key]
    q,r=divparts(n,d)
    p,b=divparts(k,d)
    fa=value(d,q,p,mem)
    fb=value(d,q+1,p,mem)
    ga=value(d,q,p+1,mem) if b else 0
    gb=value(d,q+1,p+1,mem) if b else 0
    cross=0
    for l in range(max(0,b+r-d),min(r,b)+1):
        cross+=choose(r,l)*choose(d-r,b-l)*fa**(d-r-b+l)*fb**(r-l)*ga**(b-l)*gb**l
    v=(d-r)*value(d,q,k,mem)+r*value(d,q+1,k,mem)+cross
    mem[key]=v
    return v

def divparts(n,d):
    return [n//d,n%d]

def solve(data):
    d,num,den=data
    j=1
    checks=0
    worst=[]
    while num*(j+1)>den*d*(j-1):
        cap=(num*(j+1)+den-1)//den
        mem={}
        f=[value(d,n,j,mem) for n in range(cap+1)]
        g=[value(d,n,j+1,mem) for n in range(cap+1)]
        for s in range(cap+1):
            if s<cap and g[s+1]*f[s]<g[s]*f[s+1]: return ['ratio',j,s]
            for x in range(s+2,cap+1):
                checks+=1
                if f[s+1]*f[x-1]<f[s]*f[x] or g[s+1]*g[x-1]<g[s]*g[x] or f[s+1]*g[x-1]+g[s+1]*f[x-1]<f[s]*g[x]+g[s]*f[x]:
                    return ['score',j,s,x]
        j+=1
    return [d,num,den,j-1,checks]
