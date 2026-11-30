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
    d,j,lo,hi=data
    ep=1000000
    p0=d*j
    den=(d-1)*p0-1
    num=(d-1)*(p0+1)
    stop=(num*(hi+j+2)-1)//den
    mem={}
    f=[value(d,i,j,mem) for i in range(stop+2)]
    g=[value(d,i,j+1,mem) for i in range(stop+2)]
    counts=[0,0,0,0]
    misses=[]
    for s in range(lo,hi+1):
        xmax=(num*(s+j+2)-1)//den
        size=xmax-s+1
        # If the largest cell is dense, all smaller X are also dense.
        dc=max(d,6)
        dense_end=dc*j//2-1
        left=max(s,dense_end+1)
        counts[0]=counts[0]+max(0,min(xmax,dense_end)-s+1)
        if left>xmax: continue
        if s<=j:
            misses.append([s,left,xmax,-1])
            continue
        # Scalar local LC implies endpoint upper growth at X decreases in X.
        # TP2 says lower growth of the light state <= that of the heavy state.
        # Check the smallest X with lower growth >= relative gain times largest.
        a,b=left,xmax+1
        while a<b:
            mid=(a+b)//2
            y=(d-1)*d*s
            if ep*y*f[s+1]*g[mid]>=(ep+1)*(y+1)*f[s]*g[mid+1]:
                b=mid
            else:
                a=mid+1
        counts[1]=counts[1]+xmax-a+1
        x=a-1
        if x<left: continue
        # For all remaining X, this worst endpoint has largest spread and smallest credit.
        wnum=(ep+1)*g[x+1]*f[s]
        wden=ep*f[x+1]*g[s]
        if wnum<=2*wden and x+1<=d*j:
            counts[2]=counts[2]+x-left+1
            continue
        gnum=(d-1)*(d*s-2*(x+1))
        # L=(d-1)s_actual-t-sum(local siblings).
        # t+sum <= (2-2/d)x_actual - 1, and P>=d.
        if wnum<2*wden and gnum>=0:
            gap=gnum+1
            h=s+1
            credit=6*h**3+6*gap*j*h*h+3*gap*(gap-1)*j*j*h+gap*(gap-1)*(gap-2)*j**3
            if credit*(2*wden-wnum)>=24*wden*h**3:
                counts[3]=counts[3]+x-left+1
                continue
        misses.append([s,left,x,int(wnum<2*wden)])
    return [d,j,lo,hi,counts,misses]
