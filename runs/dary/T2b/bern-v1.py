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



def binomial(n,k):
    if k<0 or k>n:
        return 0
    x=1
    for i in range(1,k+1):
        x=x*(n-i+1)//i
    return x


def basis(n,js,bounded,nom,den):
    out=[]
    for j in range(len(js)):
        order=js[j]
        row=[]
        for e in range(n+1):
            a=0
            if bounded[j]:
                for h in range(max(0,order+e-n),min(e,order)+1):
                    a+=binomial(e,h)*binomial(n-e,order-h)*(nom**h)*(den**(n-h))
            else:
                a=binomial(e,order)
            row.append(a)
        out.append(row)
    return out


def evalbasis(pats,ta,tb,u,v):
    ans=0
    for s in pats:
        if s[0]>=u and s[1]>=v:
            x=1
            for j in range(len(ta)):
                x=x*ta[j][s[2][j]]*tb[j][s[3][j]]
            ans+=x
    return ans


def compress(terms,m):
    vals=[]
    for z in terms:
        a=[sum([1 for k in z[2] if k>=j+1]) for j in range(m-1)]
        b=[sum([1 for k in z[3] if k>=j+1]) for j in range(m-1)]
        vals.append([z[0],z[1],a,b])
    return vals


def solve(data):
    ix,c,seed,trials,nom,den=data
    r=cases()[ix]
    m=max(r[0]+r[1]+r[2])+1
    R=compress(patterns(r,c),m)
    T=compress(patterns([[r[j][i] for j in range(3)] for i in range(3)],c),m)
    bounded=[any([min(row)<=j and j<max(row) for row in r]) for j in range(m-1)]
    for it in range(trials):
        ja=[]
        jb=[]
        for jj in range(m-1):
            seed=(seed*48271)%2147483647
            ja.append(seed%(4*(3-c)+1))
            seed=(seed*48271)%2147483647
            jb.append(seed%(4*c+1))
        seed=(seed*48271)%2147483647
        u=seed%m
        seed=(seed*48271)%2147483647
        v=seed%m
        ta=basis(4*(3-c),ja,bounded,nom,den)
        tb=basis(4*c,jb,bounded,nom,den)
        old=evalbasis(R,ta,tb,u,v)
        new=evalbasis(T,ta,tb,u,v)
        if new<old:
            return {'fail':[r,c,bounded,ja,jb,u,v,old,new]}
    return {'n':trials,'rank':m}
