def rational(a,b):
    u,v=abs(a),abs(b)
    while v:
        u,v=v,u%v
    if b<0:
        u=-u
    return [a//u,b//u]

def add(x,y):
    return rational(x[0]*y[1]+x[1]*y[0],x[1]*y[1])

def minus(x,y):
    return rational(x[0]*y[1]-x[1]*y[0],x[1]*y[1])

def times(x,y):
    return rational(x[0]*y[0],x[1]*y[1])

def power(x,e):
    return [x[0]**e,x[1]**e]

def smaller(x,y):
    return x[0]*y[1]<y[0]*x[1]

def L(j):
    r=j%3
    return times([3**(j-1)-1,3**(j-1)],rational(2*j*j-r*(3-r),2))

def shifted(j,S):
    return times(L(j),power(rational(S+j,S),j-2))

def closure(k,S):
    p,r=k//3,k%3
    sz=[p]*(3-r)+[p+1]*r
    eta=power(rational(S-p-1,S),p+1)
    square=times(eta,eta)
    ray=times(rational(2*sz[2],2*p-1),rational(S+p,S))
    parent=times(shifted(k,S),times(power(ray,k-2),[1,3**k-3]))
    margins=[]
    for a,b in [(0,1),(0,2),(1,2)]:
        i,j=sz[a],sz[b]
        cost=times([1,2],add(shifted(i,S),shifted(j,S)))
        crossed=times(eta,minus(times([i*j,1],square),cost))
        margins.append(minus(crossed,parent))
    mixed_ok=(r==0 or smaller(shifted(p+1,S),times([3*p*(p+1),1],square)))
    okay=mixed_ok
    scaled=[]
    for m in margins:
        if m[0]<=0:
            okay=False
        scaled.append((10**9*m[0])//m[1])
    return [okay,min(scaled)]

def finite_size(k,S):
    p,r=k//3,k%3
    high=p+1 if r else p
    cnt=0
    for s in range(p,S):
        first=s+2
        last=(2*high*(s+p)-1)//(2*p-1)
        if last>=first:
            cnt+=last-first+1
    return cnt

def cross(h,g,s,m,x):
    return g[s]*h[m]*h[x]+h[s]*g[m]*h[x]+h[s]*h[m]*g[x]

def telescope(h,g,s,m,x):
    answer=[0,1]
    for t in range(s,x-1):
        base=h[t+1]**2-h[t]*h[t+2]
        mix=2*h[t+1]*g[t+1]-h[t]*g[t+2]-g[t]*h[t+2]
        B=[0,1]
        for a in [s,m,x-1]:
            B=add(B,rational(g[a],h[a]))
        for a in [t,t+1]:
            B=minus(B,rational(g[a],h[a]))
        A=rational(h[s]*h[m]*h[x-1],h[t]*h[t+1])
        answer=add(answer,times(A,add([mix,1],times([base,1],B))))
    direct=cross(h,g,s+1,m,x-1)-cross(h,g,s,m,x)
    return [answer==[direct,1],direct]

def audit_constants():
    # p >= 20, s >= 32 p sqrt(p), sqrt(p) >= 4, sqrt(p) <= p/4.
    near=add([2,20],[2,128])
    spread=add(add([202,100*20],[602,100*128]),[4,1024])
    growth=add([42,10],[202*20,10*32*4])
    grows_faster=smaller([202,10*32*4],[1,2])
    symmetry=minus([3*5,6],[2,1])
    localization=(smaller(near,[12,100]) and smaller(spread,[1,6])
                  and smaller([20*1024,20*1024-1],[101,100])
                  and grows_faster and smaller(growth,[17,2]) and symmetry==[1,2])
    # Scale by p, and use monotonic worst-case ratios at p = 16.
    loss=add([272,1352],[1,100])
    coeff=minus(minus([63,64],[1,32]),times([3,5],power([17,16],2)))
    derivative=times([48,17],power([63,64],2))
    quadratic=(smaller(loss,[1,4]) and smaller([1,4],coeff)
               and smaller([161,160],derivative) and 64*13>=40*16
               and 2**(3*(16-1))>=10*16 and 256*22+2<=8192)
    return [localization,quadratic,spread,coeff]

def linear_constants():
    # Uniform terminal-window bounds for P > 1 and P = 1, respectively.
    shrink=add(times([2,48],add([1,1],[1,2032])),[2*(16+2),127*16])
    long_terminal=times([6,100],add([101,100],[94,127]))
    short_terminal=add(add([202,2000],[4,128]),add([202,12800],[4*47,128**2]))
    inflation=[144,3**45]
    ok=(smaller(shrink,[6,100]) and smaller(long_terminal,[106,1000])
        and smaller(inflation,[1,1000]) and smaller(add([106,1000],[1,1000]),[1,6])
        and smaller(short_terminal,[1,6])
        and smaller(add([42,10],[42*20,1280]),[8,1]) and smaller([42,1280],[1,2])
        and 139*(2*20-1)>258*(20+1))
    transitions=[]
    for w in [20,47,48,143,144,431,432]:
        factor=1
        while w//(3*factor)>=16:
            factor*=3
        terminal=w//factor
        if terminal<16 or terminal>47:
            ok=False
        transitions.append([w,factor,terminal])
    return [ok,shrink,short_terminal,transitions]

def solve(data):
    if type(data) is not dict or data.get('scope')!='Q2' or len(data)!=1:
        return {'valid_input':False}
    values=[]
    success=True
    for k,S in [(13,2560),(14,2560),(15,3072)]:
        v=closure(k,S)
        success=success and v[0]
        values.append([k,S,finite_size(k,S),v[1]])
    h=[6,11,14,23,24,41,47]
    g=[20,11,36,17,31,15,31]
    a=telescope(h,g,0,3,6)
    b=telescope(g,h,0,3,6)
    constants=audit_constants()
    linear=linear_constants()
    success=success and a[0] and b[0] and constants[0] and constants[1] and linear[0]
    return {'verdict':'accept' if success else 'reject','paper_tail_cutoff_census_and_margin_times_billion':values,'two_orientations_signed_controls':[a,b],'localization_and_quadratic_controls':constants,'linear_bounds_and_terminal_transitions':linear}
