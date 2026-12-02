def choose_table():
    tab = [[1]]
    for n in range(1,62):
        prev = tab[-1]
        row = [1]
        for j in range(1,n):
            row.append(prev[j-1]+prev[j])
        row.append(1)
        tab.append(row)
    return tab


def choose(tab,n,j):
    if j<0 or j>n:
        return 0
    return tab[n][j]


def same(tab,m,u,v,j):
    if j<0 or j>m:
        return 0
    return tab[m][j]*(u**(m-j))*(v**j)


def solve(data):
    if type(data) is not dict or len(data)!=1 or 'd' not in data:
        return {'error':'input'}
    d=data['d']
    if type(d) is not int or d<4 or d>60:
        return {'error':'arity'}
    tab=choose_table()
    A=[0,0]
    B=[0,0]
    active=max(0,min(d,61-2*d))
    counts=[[0]*(active+1),[0]*(active+1)]
    for n in range(2,62):
        q=n//d
        h=n%d
        l=d-h
        square=l*q*q+h*(q+1)*(q+1)
        cube=l*q*q*q+h*(q+1)*(q+1)*(q+1)
        B.append(l*B[q]+h*B[q+1]+(n*n*n-3*n*square+2*cube)//6)
        A.append(choose(tab,n,2))
        row=[0]*(active+1)
        for j in range(1,min(n-2*d,active)+1):
            root=0
            for i in range(max(0,j-l),min(j,h)+1):
                root+=same(tab,h,A[q+1],B[q+1],i)*same(tab,l,A[q],B[q],j-i)
            row[j]=l*counts[q][j]+h*counts[q+1][j]+root
        counts.append(row)
    n_kernel=0
    n_loss=0
    min_gain=None
    min_args=[]
    for s in range(2,30):
        m=d-2
        others=[]
        for a in range(m+1):
            others.append(same(tab,m,A[s],B[s],a))
        for x in range(max(d+1,s+2),2*s+4):
            left=[A[s]*A[x], A[s]*B[x]+B[s]*A[x], B[s]*B[x]]
            right=[A[s+1]*A[x-1], A[s+1]*B[x-1]+B[s+1]*A[x-1], B[s+1]*B[x-1]]
            gain=[right[i]-left[i] for i in range(3)]
            if min(gain)<0:
                return {'fail_kernel':[d,s,x,gain]}
            n_kernel+=1
            for j in range(1,min(x-2*d,active)+1):
                cross=0
                for i in range(max(0,j-m),min(2,j)+1):
                    cross+=gain[i]*others[j-i]
                net=cross+counts[s+1][j]-counts[s][j]+counts[x-1][j]-counts[x][j]
                if net<0:
                    return {'fail_score':[d,s,x,j,net]}
                n_loss+=1
                if min_gain is None or net<min_gain:
                    min_gain=net
                    min_args=[s,x,j]
    ctrl=None
    if d==4:
        j=1
        s=2
        x=61
        m=2
        # Two stationary cherries and one triple target. The old/new crossing
        # coefficients have no contribution from a stationary triple at s=2.
        dg=A[s+1]*B[x-1]+B[s+1]*A[x-1]-A[s]*B[x]-B[s]*A[x]
        ctrl=dg*A[2]*A[2]+counts[3][1]-counts[2][1]+counts[60][1]-counts[61][1]
        if ctrl>=0:
            return {'fail_control':ctrl}
    return {'d':d,'pairs':n_kernel,'scores':n_loss,'min':min_gain,'args':min_args,'far_control':ctrl}
