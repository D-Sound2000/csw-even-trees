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


def patterns(rows,c):
    terms=[]
    for i in range(3):
        for j in range(3):
            if i==j:
                continue
            l=3-i-j
            for e in range(3):
                for f in range(3):
                    h=rows[j][e]
                    v=rows[l][f]
                    for mask in range(8):
                        bits=[mask%2,(mask//2)%2,mask//4]
                        if sum(bits)!=c:
                            continue
                        A=[h]*(3-c)+[v]*(3-c)
                        B=[h]*c+[v]*c
                        for k in range(3):
                            if bits[k]==1:
                                B+=[rows[i][k]]*2
                            else:
                                A+=[rows[i][k]]*2
                        terms.append([h,v,sorted(A),sorted(B)])
    return terms


def ccoeff(slots,thresholds):
    prod=1
    j=0
    for i in range(len(slots)):
        while j<len(slots) and slots[len(slots)-1-j]>=thresholds[i]:
            j+=1
        if j<=i:
            return 0
        prod=prod*(j-i)
    return prod


def evalsum(terms,ta,tb,u,v):
    ans=0
    for e in terms:
        if e[0]>=u and e[1]>=v:
            ans+=ccoeff(e[2],ta)*ccoeff(e[3],tb)
    return ans


def solve(d):
    mats=cases()
    if len(d)==0:
        return {'mats':mats}
    ix,c,seed,trials=d
    r=mats[ix]
    R=patterns(r,c)
    T=patterns([[r[j][i] for j in range(3)] for i in range(3)],c)
    height=max(r[0]+r[1]+r[2])+1
    for it in range(trials):
        ta=[]
        tb=[]
        for v in range(4*(3-c)):
            seed=(seed*48271)%2147483647
            ta.append(seed%height)
        for v in range(4*c):
            seed=(seed*48271)%2147483647
            tb.append(seed%height)
        ta=sorted(ta)[::-1]
        tb=sorted(tb)[::-1]
        seed=(seed*48271)%2147483647
        u=seed%height
        seed=(seed*48271)%2147483647
        v=seed%height
        old=evalsum(R,ta,tb,u,v)
        new=evalsum(T,ta,tb,u,v)
        if new<old:
            return {'fail':[r,c,ta,tb,u,v,old,new]}
    return {'trials':trials,'rank':height,'mat':r}
