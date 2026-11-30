def grids(data):
    out=[]
    g1,g2,r0,r1,r2=data
    pos=0
    A=[]
    for l,r in [[0,r0],[g1,r1],[g1+g2,r2]]:
        A.append([l+(1 if (j-pos)%3<r else 0) for j in range(3)])
        pos+=r
    B=[[A[i][j] for i in range(3)] for j in range(3)]
    return [A,B]

def rowscore(grid,F,R,H,h,u,v):
    # u,v = number of high light slots in the full rows.
    powers=[]
    sums=[]
    for row in grid:
        rank=[R[x] for x in row]
        f=F[row[0]]*F[row[1]]*F[row[2]]
        e=[1,sum(rank),rank[0]*rank[1]+rank[1]*rank[2]+rank[2]*rank[0],rank[0]*rank[1]*rank[2]]
        powers.append([f*x for x in e])
        sums.append(sum([H[x] for x in row]))
    result=0
    for i in range(3):
        j=(i+1)%3
        k=(i+2)%3
        z=powers[j][u]*powers[k][v]
        if u!=v:
            z+=powers[j][v]*powers[k][u]
        result+=sums[i]*z
    return result

def solve(data):
    g1,g2,r0,r1,r2,q=data
    a,b=grids(data[:5])
    caps=sorted(set(a[0]+a[1]+a[2]))
    n=max(caps)+1
    bad=[]
    num=0
    first=[None]*16
    for fl in [1,8]:
        for fh in caps:
            f=[1+x+fl*max(x-fh,0) for x in range(n)]
            for rh in caps:
                r=[9 if x>=rh else 1 for x in range(n)]
                for h in caps:
                    if h<=max(a[0]): continue
                    H=[f[x]**2*r[x]**q*(x>=h) for x in range(n)]
                    for u in range(4):
                        for v in range(u,min(3,u+1)+1):
                            av=rowscore(a,f,r,H,q,u,v)
                            bv=rowscore(b,f,r,H,q,u,v)
                            num+=1
                            key=4*u+v
                            if bv<av and first[key] is None:
                                first[key]=[fl,fh,rh,h,av,bv]
    return {"layout":data,"num":num,"witness":first}
