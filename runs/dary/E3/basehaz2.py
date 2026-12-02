def make_grid(g1,g2,r1,r2,r3):
    A=[]
    start=0
    for a,r in [[0,r1],[g1,r2],[g1+g2,r3]]:
        A.append([a+(1 if (i-start)%3<r else 0) for i in range(3)])
        start+=r
    return A

def spectrum(v,n,g1,g2):
    # f at compressed capacity x is a nonnegative linear combination
    # of a constant, n hinge basis elements, and possible wide-gap steps.
    funcs=[[1]*(n+1)]
    for y in range(n):
        funcs.append([max(0,x-y)+(2 if y==0 else 0) for x in range(n+1)])
    if g1==2:
        funcs.append([1 if x>=g1 else 0 for x in range(n+1)])
    if g2==2:
        funcs.append([1 if x>=g1+g2 else 0 for x in range(n+1)])
    forms=[]
    for x in range(n+1):
        cells=[]
        for i in range(len(funcs)):
            if funcs[i][x]:
                cells.append([9**i,funcs[i][x]])
        forms.append(cells)
    return forms

def terms(A,h,result,sign):
    for i in range(3):
        vals=A[(i+1)%3]+A[(i+2)%3]
        for x in A[i]:
            if x>=h:
                term=tuple(sorted(vals+[x,x]))
                result[term]=result.get(term,0)+sign

def solve(data):
    g1,g2,r1,r2,r3,h,exp,exp2=data
    A=make_grid(g1,g2,r1,r2,r3)
    V=sorted(set(A[0]+A[1]+A[2]))
    if h not in V:
        return {"tested":0}
    B=[[A[i][j] for i in range(3)] for j in range(3)]
    T={}
    terms(A,h,T,-1)
    terms(B,h,T,1)
    forms=spectrum(V,max(V),g1,g2)
    coeff={}
    for atom in T:
        mult=T[atom]
        if not mult:
            continue
        poly={0:mult}
        for ix in range(len(atom)):
            x=atom[ix]
            nxt={}
            for degree in poly:
                weight=poly[degree]
                for c in forms[x]:
                    z=degree+c[0]
                    if z%9>exp or z%9+7-ix<exp or (z//9)%9>exp2 or (z//9)%9+7-ix<exp2:
                        continue
                    nxt[z]=nxt.get(z,0)+weight*c[1]
            poly=nxt
        for degree in poly:
            weight=poly[degree]
            coeff[degree]=coeff.get(degree,0)+weight
    count=0
    worst=0
    witness=None
    for k in coeff:
        v=coeff[k]
        if v<0:
            count+=1
            if v<worst:
                worst=v
                witness=k
    return {"tested":1,"terms":len(coeff),"negative":count,"least":worst,"witness":witness}
