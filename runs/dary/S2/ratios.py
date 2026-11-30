def solve(data):
    nmax=data['n']
    jmax=data['upper']
    start=data['lower']
    tab=[[0]*(jmax+2) for n in range(nmax+1)]
    for n in range(1,nmax+1):
        tab[n][1]=n
        q=n//3
        r=n%3
        slots=[q]*(3-r)+[q+1]*r
        for j in range(2,min(jmax+1,n)+1):
            p=j//3
            b=j%3
            vals=[]
            within=0
            for a in slots:
                f=1
                if p>0:
                    f=tab[a][p]
                vals.append([f,tab[a][p+1]])
                within+=tab[a][j]
            x,y,z=vals[0],vals[1],vals[2]
            prod=x[0]*y[0]*z[0]
            if b==1:
                prod=x[1]*y[0]*z[0]+x[0]*y[1]*z[0]+x[0]*y[0]*z[1]
            if b==2:
                prod=x[1]*y[1]*z[0]+x[0]*y[1]*z[1]+x[1]*y[0]*z[1]
            tab[n][j]=within+prod
    result=[]
    for j in range(start,jmax+1):
        normbad=[]
        ratio=[0,1,0,0]
        nearbad=[]
        relevant=0
        for n in range(j+1,nmax):
            u=tab[n][j]
            v=tab[n][j+1]
            f=tab[n+1][j]
            g=tab[n+1][j+1]
            if g*u*(n-j)>v*f*(n+1-j) and len(normbad)<2:
                normbad.append(n)
            a=n+1
            s=((2*j-1)*a)//(2*(j+1))-j+1
            s=max(s,j+1)
            if s>a-2:
                continue
            if a<3*j+1:
                continue
            if s>=len(tab):
                continue
            h=v*tab[s][j]
            k=u*tab[s][j+1]
            if h*ratio[1]>k*ratio[0]:
                ratio=[h,k,s,a]
            if h>2*k and len(nearbad)<2:
                nearbad.append([s,a])
            relevant+=1
        result.append([j,normbad,ratio[2],ratio[3],(1000*ratio[0])//ratio[1],nearbad,relevant])
    return result
