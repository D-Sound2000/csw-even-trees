def value(d, n, k, memo):
    if k == 0:
        return 1
    if k > n:
        return 0
    if k == 1:
        return n
    if k == n:
        return 1
    key = (n,k)
    if key in memo:
        return memo[key]
    a = n // d
    r = n % d
    part = [a] * (d-r) + [a+1] * r
    ans = score(d,part,k,memo)
    memo[key] = ans
    return ans

def score(d,part,k,memo):
    if k == 1:
        return sum(part)
    m = k // d
    b = k % d
    within = 0
    coeff = [1] + [0]*b
    for x in part:
        within += value(d,x,k,memo)
        u = value(d,x,m,memo)
        v = value(d,x,m+1,memo) if b else 0
        for j in range(b,0,-1):
            coeff[j] = coeff[j]*u + coeff[j-1]*v
        coeff[0] = coeff[0]*u
    return within + coeff[b]

def make_grid(g1,g2,r1,r2,r3):
    A=[]
    start=0
    for a,r in [[0,r1],[g1,r2],[g1+g2,r3]]:
        A.append([a+(1 if (i-start)%3<r else 0) for i in range(3)])
        start+=r
    return A

def profile(row,tab,t,cache):
    key=tuple(sorted(row))
    if key in cache:
        return cache[key]
    f=[tab[x][0] for x in row]
    g=[tab[x][1] for x in row]
    v0=f[0]*f[1]*f[2]
    v1=g[0]*f[1]*f[2]+f[0]*g[1]*f[2]+f[0]*f[1]*g[2]
    v2=f[0]*g[1]*g[2]+g[0]*f[1]*g[2]+g[0]*g[1]*f[2]
    v3=g[0]*g[1]*g[2]
    v=[v0,v1,v2,v3]
    ans=[v[t],v[t+1],sum([tab[x][2] for x in row]),sum([tab[x][3] for x in row])]
    cache[key]=ans
    return ans

def bucket(A,tab,t,cache):
    v=[profile(row,tab,t,cache) for row in A]
    ans=[0]*5
    for i in range(3):
        h=v[i]
        z=v[(i+1)%3]
        w=v[(i+2)%3]
        pair0=z[0]*w[0]
        pair1=z[0]*w[1]+z[1]*w[0]
        pair2=z[1]*w[1]
        ans[0]=ans[0]+h[2]*pair0
        ans[1]=ans[1]+h[2]*pair1
        ans[2]=ans[2]+h[3]*pair0
        ans[3]=ans[3]+h[2]*pair2
        ans[4]=ans[4]+h[3]*pair1
    return ans

def solve(data):
    q,t,lo,hi,gs=data
    p=3*q+t
    memo={}
    tab={}
    cache={}
    first=[None]*8
    counts=[0]*8
    active=[0]*8
    cells=0
    for v in range(lo,hi+1):
        for G in gs:
            g1,g2=G
            levels=[v,v+1,v+g1,v+g1+1,v+g1+g2,v+g1+g2+1]
            for x in levels:
                if x not in tab:
                    tab[x]=[value(3,x,y,memo) for y in [q,q+1,p,p+1]]
            for r1 in range(3):
                for r2 in range(3):
                    if g1==0 and r2<r1:
                        continue
                    for r3 in range(3):
                        if g2==0 and r3<r2:
                            continue
                        raw=make_grid(g1,g2,r1,r2,r3)
                        A=[[x+v for x in row] for row in raw]
                        B=[[A[i][j] for i in range(3)] for j in range(3)]
                        old=bucket(A,tab,t,cache)
                        new=bucket(B,tab,t,cache)
                        old=old+[old[0],old[1]+old[2],old[3]+old[4]]
                        new=new+[new[0],new[1]+new[2],new[3]+new[4]]
                        for i in range(8):
                            if old[i]+new[i]:
                                active[i]=active[i]+1
                            if new[i]<old[i]:
                                counts[i]=counts[i]+1
                                if first[i] is None:
                                    first[i]=[A,old[i],new[i]]
                        cells+=1
    return {"job":data[:4],"cells":cells,"negative":counts,"active":active,"first":first}
