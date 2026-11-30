def cases():
    result=[]
    for r in range(3):
        for s in range(3):
            for t in range(3):
                for g in range(3):
                    for h in range(3):
                        n=[r,3*g+s,3*(g+h)+t]
                        if n[0]>n[1] or n[1]>n[2]:
                            continue
                        R=[]
                        offset=0
                        for x in n:
                            R.append([x//3+(1 if (j-offset)%3<x%3 else 0) for j in range(3)])
                            offset=(offset+x%3)%3
                        vals=sorted(set(R[0]+R[1]+R[2]))
                        R=[[sum([1 for a in vals if a<z]) for z in row] for row in R]
                        if R not in result:
                            result.append(R)
    return result


def profile(cell,a,b,u,v,c):
    rows=[]
    for row in cell:
        triple=0
        for m in range(8):
            bits=[m%2,(m//2)%2,m//4]
            if sum(bits)==c:
                term=1
                for j in range(3):
                    val=b[row[j]] if bits[j] else a[row[j]]
                    term=term*val*val
                triple+=term
        R=0
        S=0
        for t in row:
            z=(a[t]**(3-c))*(b[t]**c)
            R+=z*u[t]
            S+=z*v[t]
        rows.append([triple,R,S])
    total=0
    for i in range(3):
        j=(i+1)%3
        k=(i+2)%3
        total+=rows[i][0]*(rows[j][1]*rows[k][2]+rows[j][2]*rows[k][1])
    return total



def solve(data):
    ix,seed,trials,limit=data
    r=cases()[ix]
    cols=[[r[j][i] for j in range(3)] for i in range(3)]
    m=max(r[0]+r[1]+r[2])+1
    for z in range(trials):
        vals=[]
        for n in range(2):
            v=[1]
            for j in range(m-1):
                seed=seed*48271%2147483647
                nom=100+(seed%limit)
                v=[100*t for t in v]+[v[-1]*nom]
            vals.append(v)
        for c in range(3):
            aa=vals[0]
            bb=vals[1]
            for u in range(m):
                for v in range(u,m):
                    U=[1 if j>=u else 0 for j in range(m)]
                    V=[1 if j>=v else 0 for j in range(m)]
                    old=profile(r,aa,bb,U,V,c)
                    new=profile(cols,aa,bb,U,V,c)
                    if new<old:
                        return {'fail':[r,c,aa,bb,U,V,old,new]}
    return {'n':trials,'rank':m}
