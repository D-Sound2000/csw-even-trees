def build(k,N):
    f=[[0]*(k+1) for n in range(N+1)]
    f[1][1]=1
    for n in range(2,N+1):
        m,r=n//3,n%3
        v=[m]*(3-r)+[m+1]*r
        f[n][1]=n
        for j in range(2,min(n,k)+1):
            w,b=j//3,j%3
            p=[1]+[0]*b
            total=0
            for x in v:
                total+=f[x][j]
                u=f[x][w] if w else 1
                z=f[x][w+1]
                for t in range(b,0,-1):
                    p[t]=p[t]*u+p[t-1]*z
                p[0]=p[0]*u
            f[n][j]=p[b]+total
    return f

def factors(k,f,z,s,t):
    q,b=k//3,k%3
    a=f[z][q]
    v=f[z][q+1] if b else 0
    if b==0:
        return a*f[s][q]*f[t][q]
    if b==1:
        return a*(f[s][q]*f[t][q+1]+f[s][q+1]*f[t][q])+v*f[s][q]*f[t][q]
    return v*(f[s][q]*f[t][q+1]+f[s][q+1]*f[t][q])+a*f[s][q+1]*f[t][q+1]

def solve(data):
    k,lo,hi,mode=data
    q,b=k//3,k%3
    cap=q+(1 if b else 0)
    N=2*cap*(hi+q)//(2*q-1)+2
    f=build(k,N)
    worst=[0,1,0,0,0]
    worst_summand=[0,1,0,0,0]
    fails=[]
    point_fails=[]
    zeros=0
    pairs=0
    cases=0
    for s in range(lo,hi+1):
        xmax=(2*cap*(s+q)-1)//(2*q-1)
        for x in range(s+2,xmax+1):
            loss=f[x][k]-f[x-1][k]-f[s+1][k]+f[s][k]
            pairs+=1
            mids=range(s,x+1) if mode==0 else [s]
            for m in mids:
                gain=factors(k,f,m,s+1,x-1)-factors(k,f,m,s,x)
                cases+=1
                if gain<loss and len(fails)<3:
                    fails.append([s,m,x,gain,loss])
                if gain==loss:
                    zeros+=1
                if gain>0 and loss*worst[1]>worst[0]*gain:
                    worst=[loss,gain,s,m,x]
                # Uniform telescoped summand at t=x-2, evaluated with base s;
                # its value is gain(x)-gain(x-1) at fixed s,m.
                prior=0 if x==s+2 else factors(k,f,m,s+1,x-2)-factors(k,f,m,s,x-1)
                step_gain=gain-prior
                step_loss=f[x][k]+f[x-2][k]-2*f[x-1][k]
                if step_gain<step_loss and len(point_fails)<4:
                    point_fails.append([s,m,x,step_gain,step_loss])
                if step_gain>0 and step_loss*worst_summand[1]>worst_summand[0]*step_gain:
                    worst_summand=[step_loss,step_gain,s,m,x]
    return {"k":k,"s_bounds":[lo,hi],"all_middle":mode==0,"pairs":pairs,"cases":cases,"zero_net":zeros,"failures":fails,"worst_loss_over_gain":worst,"local_fail":point_fails,"worst_summand":worst_summand}
