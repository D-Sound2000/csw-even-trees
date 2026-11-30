def solve(data):
    d=data['d']
    nmax=data['n']
    jmax=data['j']
    table=[[1,n]+[0]*jmax for n in range(nmax+1)]
    for j in range(2,jmax+2):
        p=j//d
        r=j%d
        for n in range(1,nmax+1):
            c=[1]+[0]*r
            for i in range(d):
                m=n//d
                if i<n%d:
                    m+=1
                for h in range(r,0,-1):
                    c[h]=c[h]*table[m][p]+c[h-1]*table[m][p+1]
                c[0]=c[0]*table[m][p]
            table[n][j]=c[r]
    cells=0
    for a in range(2,nmax+1):
        for b in range(a-1):
            for j in range(jmax+1):
                high=table[a]
                low=table[b]
                x=table[a-1]
                y=table[b+1]
                D0=x[j]*y[j]-high[j]*low[j]
                D2=x[j+1]*y[j+1]-high[j+1]*low[j+1]
                D1=x[j]*y[j+1]+x[j+1]*y[j]-high[j]*low[j+1]-high[j+1]*low[j]
                T=high[j+1]*low[j]-high[j]*low[j+1]
                if min(D0,D1,D2,T)<0:
                    return ['fail',d,j,a,b,D0,D1,D2,T]
                cells+=1
    return [d,nmax,jmax,cells,'passed']
