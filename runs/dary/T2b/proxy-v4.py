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



def terms(rows,aa,bb,c,m):
    t=[]
    co=[[] for i in range(m)]
    for row in rows:
        a=[aa[x]*aa[x] for x in row]
        b=[bb[x]*bb[x] for x in row]
        if c==0:
            t.append(a[0]*a[1]*a[2])
        elif c==1:
            t.append(b[0]*a[1]*a[2]+a[0]*b[1]*a[2]+a[0]*a[1]*b[2])
        else:
            t.append(b[0]*b[1]*a[2]+a[0]*b[1]*b[2]+b[0]*a[1]*b[2])
        z=[(aa[x]**(3-c))*(bb[x]**c) for x in row]
        for h in range(m):
            co[h].append(sum([z[j] for j in range(3) if row[j]>=h]))
    return [t,co]


def calc(w,u,v):
    t=w[0]
    h=w[1][u]
    j=w[1][v]
    return t[0]*(h[1]*j[2]+h[2]*j[1])+t[1]*(h[0]*j[2]+h[2]*j[0])+t[2]*(h[0]*j[1]+h[1]*j[0])


def solve(data):
    ix,seed,trials,limit=data
    r=cases()[ix]
    cols=[[r[j][i] for j in range(3)] for i in range(3)]
    m=max(r[0]+r[1]+r[2])+1
    for z in range(trials):
        va=[1]
        vb=[1]
        for j in range(m-1):
            local=any([min(row)<=j and j<max(row) for row in r])
            cap=30 if local else limit
            seed=seed*48271%2147483647
            ra=100+(seed%cap)
            seed=seed*48271%2147483647
            rb=100+(seed%cap)
            va=[100*t for t in va]+[va[-1]*min(ra,rb)]
            vb=[100*t for t in vb]+[vb[-1]*max(ra,rb)]
        vals=[va,vb]
        for c in range(3):
            x=terms(r,vals[0],vals[1],c,m)
            y=terms(cols,vals[0],vals[1],c,m)
            for u in range(m):
                for v in range(u,m):
                    old=calc(x,u,v)
                    new=calc(y,u,v)
                    if new<old:
                        return {'fail':[r,c,vals,u,v,old,new]}
    return {'n':trials,'rank':m}
