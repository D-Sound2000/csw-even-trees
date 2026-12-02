def choose(n,r):
    v=1
    for h in range(1,r+1):
        v=v*(n+1-h)//h
    return v

def stats(d,m):
    f=[]
    g=[]
    for n in [m-1,m,m+1]:
        f.append(n*(n-1)//2)
        g.append(n*(n-1)*(n-2)//6-max(n-d,0)*(n-2))
    k0=f[1]*f[1]-f[0]*f[2]
    k1=2*f[1]*g[1]-f[0]*g[2]-g[0]*f[2]
    return [k0,g[1]*g[1]-g[0]*g[2],f[1]*k1-g[1]*k0,f[1]*g[2]-g[1]*f[2]]

def solve(data):
    if type(data) is not list or len(data)!=2:
        return ['invalid']
    case,entry=data
    if type(case) is not int or type(entry) is not int or case<0 or case>2 or entry<0 or entry>3:
        return ['invalid']
    vals=[]
    for u in range(8):
        row=[]
        for v in range(8):
            if case==0:
                m=2+u
                d=m+1+v
            elif case==1:
                m=3+u
                d=m
            else:
                d=2*(1+u)+1+v
                m=d+1+u
            row.append(stats(d,m)[entry])
        vals.append(row)
    nonzero=[]
    for i in range(8):
        for j in range(8):
            c=0
            for a in range(i+1):
                for b in range(j+1):
                    c+=choose(i,a)*choose(j,b)*(-1)**(i+j-a-b)*vals[a][b]
            if c<0 or (i+j>7 and c):
                return ['fail',case,entry,i,j,c]
            if c:
                nonzero.append([i,j,c])
    return ['pass',case,entry,nonzero]
