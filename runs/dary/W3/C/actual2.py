def choose(a,b):
    if b < 0 or b > a:
        return 0
    v = 1
    for i in range(1,b+1):
        v = v*(a+1-i)//i
    return v

def counts(d,n,k,cache):
    if k == 0:
        return 1
    if k == 1:
        return n
    if k > n:
        return 0
    if k == n:
        return 1
    key = (n,k)
    if key in cache:
        return cache[key]
    q,r = n//d,n%d
    p,c = k//d,k%d
    a = counts(d,q,p,cache)
    b = counts(d,q,p+1,cache) if c else 0
    e = counts(d,q+1,p,cache) if r else 0
    h = counts(d,q+1,p+1,cache) if (c and r) else 0
    crossing = 0
    for t in range(max(0,c+r-d),min(c,r)+1):
        crossing += choose(r,t)*choose(d-r,c-t)*h**t*e**(r-t)*b**(c-t)*a**(d-r-c+t)
    ans = crossing+(d-r)*counts(d,q,k,cache)
    if r:
        ans += r*counts(d,q+1,k,cache)
    cache[key]=ans
    return ans

def solve(data):
    d,p,hi = data
    cache={}
    totals=[0,0,0]
    first=[]
    for b in range(d):
        j=d*p+b
        for u in [j,j+1]:
            for v in [j,j+1]:
                c=v-d*p
                for q in range(u,hi+1):
                    A=counts(d,q,u,cache)
                    bm=A-counts(d,q-1,u,cache)
                    bp=counts(d,q+1,u,cache)-A
                    f=counts(d,q,p,cache)
                    g=counts(d,q,p+1,cache)
                    fm=f-counts(d,q-1,p,cache)
                    fp=counts(d,q+1,p,cache)-f
                    gm=g-counts(d,q-1,p+1,cache)
                    gp=counts(d,q+1,p+1,cache)-g
                    dm=(d-c)*fm*g+c*gm*f
                    dp=(d-c)*fp*g+c*gp*f
                    val=bm*dp+bp*dm-d*A*(dp-dm)
                    totals[0]=totals[0]+1
                    if val<0:
                        return ['actual-failure',d,p,b,u,v,q,val]
                    totals[1]=totals[1]+(val==0)
                    huge=(p+1)*q
                    tiny=p*(q-p)
                    denom=(d-c)*tiny+c*huge
                    hnum=u*(q+1)*(2*q+u-1)
                    hden=(d*q+u)*(q+u-1)
                    if hnum*denom<hden*(p*denom+c*huge):
                        return ['exact-envelope-failure',d,p,b,u,v,q]
                    if u*q*q+(q+u-1)*u*(q-p) < d*(p+1)*q*(q+u-1) and c:
                        totals[2]=totals[2]+1
                        if not first:
                            first=[d,p,b,u,v,q,val,dm,dp,bm,bp,A,f,g]
    return [totals,first]
