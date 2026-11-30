def binom(a,b):
    if b<0 or b>a:
        return 0
    c=1
    for t in range(1,min(b,a-b)+1):
        c=c*(a+1-t)//t
    return c

def count(n,k,d,cache):
    if k==0 or n==k:
        return 1
    if k>n:
        return 0
    if k==1:
        return n
    if k==2:
        return n*(n-1)//2
    if n<=d:
        return binom(n,k)
    key=(n,k)
    if key in cache:
        return cache[key]
    q,r=n//d,n%d
    p,b=k//d,k%d
    # Group assignments by the number of high target widths on high-capacity children.
    u=count(q,p,d,cache)
    v=count(q+1,p,d,cache) if r else 0
    if b==0:
        cross=u**(d-r)*v**r
    else:
        x=count(q,p+1,d,cache)
        y=count(q+1,p+1,d,cache) if r else 0
        cross=0
        for t in range(max(0,b-d+r),min(b,r)+1):
            cross+=binom(r,t)*binom(d-r,b-t)*u**(d-r-b+t)*v**(r-t)*x**(b-t)*y**t
    ans=cross+(d-r)*count(q,k,d,cache)
    if r:
        ans+=r*count(q+1,k,d,cache)
    cache[key]=ans
    return ans

def solve(data):
    if type(data) is not list or len(data)!=5 or not all([type(v) is int for v in data]):
        return ['invalid']
    mode,d,j,lo,hi=data
    if mode<0 or mode>2 or d<3 or j<1 or lo<1 or hi<lo or hi-lo>300:
        return ['invalid']
    cache={}
    if mode<2 and d!=3:
        return ['invalid']
    for n in range(lo,hi+1):
        f=count(n,j,d,cache)
        g=count(n,j+1,d,cache)
        ff=count(n+1,j,d,cache)
        gg=count(n+1,j+1,d,cache)
        if mode==2:
            if n<j+1 or 2**j*n*(f*gg-g*ff)<(f*g if n>=d*j-1 else 0):
                return ['tp-fail',d,j,n]
        else:
            fm=count(n-1,j,d,cache)
            gm=count(n-1,j+1,d,cache)
            det=[f*f-fm*ff,2*f*g-fm*gg-gm*ff,g*g-gm*gg]
            z=(n+1)//3
            u=count(z,j,d,cache)
            v=count(z,j+1,d,cache)
            if mode==1:
                parent=count(n+1,3*j,d,cache)-2*count(n,3*j,d,cache)+count(n-1,3*j,d,cache)
                if min(det[0],u*det[0]-parent,f*det[0]-2*parent)<0:
                    return ['scalar-fail',j,n]
            elif min(det)<0:
                return ['mixed-K-fail',j,n,det]
            else:
                for b in range(4):
                    k=3*j+b
                    parent=count(n+1,k,d,cache)-2*count(n,k,d,cache)+count(n-1,k,d,cache)
                    gain=(det[b]*u if b<3 else 0)+(det[b-1]*v if b>0 else 0)-parent
                    if gain<0:
                        return ['mixed-parent-fail',j,b,n,gain]
    return ['pass',mode,d,j,lo,hi,hi-lo+1]
