def values(case,u,v,which):
    if case==0:
        m=2+u
        d=m+1+v
    elif case==1:
        d=3+u
        m=d
    else:
        r=1+u
        d=2*r+1+v
        m=d+r
    f=[]
    g=[]
    for n in [m-1,m,m+1]:
        f.append(n*(n-1)//2)
        g.append(n*(n-1)*(n-2)//6-max(0,n-d)*(n-2))
    a,b,c=f
    e,h,i=g
    kf=b*b-a*c
    kg=h*h-e*i
    km=2*b*h-a*i-e*c
    out=[kf,kg,b*km-h*kf,b*i-c*h]
    return out[which]

def solve(data):
    case,which=data
    depth=8
    layer=[]
    for u in range(depth+1):
        vals=[values(case,u,v,which) for v in range(depth+1)]
        row=[]
        while len(vals)>0:
            row.append(vals[0])
            vals=[vals[i+1]-vals[i] for i in range(len(vals)-1)]
        layer.append(row)
    coeff=[]
    for i in range(depth+1):
        for j in range(depth+1):
            val=layer[0][j]
            if val<0:
                return ['negative',i,j,val]
            if val>0:
                coeff.append([i,j,val])
        layer=[[layer[a+1][b]-layer[a][b] for b in range(depth+1)] for a in range(len(layer)-1)]
    return [case,which,coeff]
