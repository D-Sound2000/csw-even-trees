def ct(n,k,mem):
    if k==0:
        return 1
    if k==1:
        return n
    if k>n:
        return 0
    if n==k:
        return 1
    key=(n,k)
    if key in mem:
        return mem[key]
    q=n//3
    r=n%3
    p=k//3
    b=k%3
    v=[q+(1 if i<r else 0) for i in range(3)]
    inside=(3-r)*ct(q,k,mem)+r*ct(q+1,k,mem)
    A=[ct(t,p,mem) for t in v]
    B=[ct(t,p+1,mem) for t in v] if b else [0,0,0]
    if b==0:
        cross=A[0]*A[1]*A[2]
    elif b==1:
        cross=B[0]*A[1]*A[2]+A[0]*B[1]*A[2]+A[0]*A[1]*B[2]
    else:
        cross=A[0]*B[1]*B[2]+B[0]*A[1]*B[2]+B[0]*B[1]*A[2]
    mem[key]=inside+cross
    return inside+cross


def derive(v):
    mat=[]
    c=0
    for x in v:
        a=x//3
        r=x%3
        mat.append([a+(1 if ((i-c)%3)<r else 0) for i in range(3)])
        c=(c+r)%3
    return [mat,[[mat[j][i] for j in range(3)] for i in range(3)]]


def report(matrix,p,b,memo):
    terms=[]
    for r in matrix:
        what=[]
        for v in [p,p+1]:
            h=v//3
            e=v%3
            A=[ct(t,h,memo) for t in r]
            B=[ct(t,h+1,memo) for t in r] if e else [0,0,0]
            if e==0:
                split=A[0]*A[1]*A[2]
            elif e==1:
                split=B[0]*A[1]*A[2]+A[0]*B[1]*A[2]+A[0]*A[1]*B[2]
            else:
                split=A[0]*B[1]*B[2]+B[0]*A[1]*B[2]+B[0]*B[1]*A[2]
            single=sum([ct(t,v,memo) for t in r])
            what.append([split,single])
        terms.append(what)
    cnt=[0,0]
    for mask in range(8):
        u=[mask%2,(mask//2)%2,mask//4]
        if sum(u)==b:
            for i in range(3):
                j=(i+1)%3
                l=(i+2)%3
                cnt[u[i]]=cnt[u[i]]+terms[i][u[i]][0]*terms[j][u[j]][1]*terms[l][u[l]][1]
    return cnt


def solve(data):
    p,b,items=data
    mem={}
    partial=[]
    minimum=None
    num=0
    for v in items:
        matrices=derive(v)
        a=report(matrices[0],p,b,mem)
        c=report(matrices[1],p,b,mem)
        net=sum(c)-sum(a)
        if net<0:
            return {'fail':[v,p,b,a,c],'count':num}
        if min(c[0]-a[0],c[1]-a[1])<0 and not partial:
            partial=[v,p,b,a,c]
        if net>0:
            if minimum is None or net<minimum:
                minimum=net
        num+=1
    return {'n':num,'minpositive':minimum,'individual_loss':partial}
