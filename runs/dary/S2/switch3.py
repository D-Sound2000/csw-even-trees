def mixed(a,b,c):
    return a[0]*(b[1]*c[2]+b[2]*c[1])+a[1]*(b[0]*c[2]+b[2]*c[0])+a[2]*(b[0]*c[1]+b[1]*c[0])

def rows(a):
    return [sum(a[0]),sum(a[1]),sum(a[2])]

def score(a,b,c):
    s=mixed(a[3],b[3],c[3])
    for i in range(3):
        s+=mixed(a[i],b[i],c[i])
    return s

def solve(data):
    gap1=data[0]
    gap2=data[1]
    mask=data[2]
    layouts=0
    cells=0
    strict=0
    for r1 in range(3):
        for r2 in range(3):
            for r3 in range(3):
                if gap1==0 and r2<r1:
                    continue
                if gap2==0 and r3<r2:
                    continue
                if r1!=mask and mask>=0:
                    continue
                os=0
                vals=[]
                for a,r in [[0,r1],[gap1,r2],[gap1+gap2,r3]]:
                    vals.append([a+(1 if (c-os)%3<r else 0) for c in range(3)])
                    os+=r
                tvals=[]
                for row in vals:
                    for x in row:
                        if x not in tvals:
                            tvals.append(x)
                old=[]
                new=[]
                for t in tvals:
                    A=[[1 if x>=t else 0 for x in row] for row in vals]
                    B=[[A[i][j] for i in range(3)] for j in range(3)]
                    A.append(rows(A))
                    B.append(rows(B))
                    old.append(A)
                    new.append(B)
                layouts+=1
                for a in range(len(tvals)):
                    for b in range(a,len(tvals)):
                        for c in range(b,len(tvals)):
                            g=score(new[a],new[b],new[c])-score(old[a],old[b],old[c])
                            cells+=1
                            if g<0:
                                return ['negative',vals,tvals[a],tvals[b],tvals[c],g]
                            if g>0:
                                strict+=1
    return [layouts,cells,strict,'all_nonnegative']
