def frac(a,b):
    h,j=abs(a),b
    while j:
        h,j=j,h%j
    return (a//h,b//h)

def prod(x,y):
    return frac(x[0]*y[0],x[1]*y[1])

def plus(x,y):
    return frac(x[0]*y[1]+x[1]*y[0],x[1]*y[1])

def neg(x):
    return (-x[0],x[1])

def gap(x,y):
    return x[0]*y[1]-y[0]*x[1]

def pw(x,y,j):
    return frac(x**j,y**j)

def L(d,i):
    e=d**(i-1)
    r=i%d
    return frac((e-1)*((d-1)*i*i-r*(d-r)),(d-1)*e)

def mix(j,b,S):
    k=3*j+b
    total=(0,1)
    sz=0
    for h in [j,j+1]:
        for l in [j,j+1]:
            i=k-h-l
            if i<j or i>j+1:
                continue
            first=prod((i*l,1),pw(S-max(i,l),S,i+l-2))
            es=plus(prod(L(3,i),pw(S+i-1,S,max(i-2,0))),prod(L(3,l),pw(S+l-1,S,max(l-2,0))))
            B=plus(first,neg(prod(es,(1,2))))
            if B[0]<=0:
                return False
            total=plus(total,prod(B,pw(S-3*h,3*S,h)))
            sz+=1
    upper=prod(prod((sz,3**k-3),L(3,k)),pw(S+k-1,S,k-2))
    return gap(total,upper)>0

def scalar(i,S):
    d=3
    thresh=plus(prod((i*i,1),pw(S-i,S,2*i-2)),neg(prod(L(d,i),pw(S+i-1,S,i-2))))
    cost1=prod((i*i,1),pw(S+d,d*S,2*i-2))
    cost2=prod((1,d**(2*i-2)),plus(prod((i*i,2),pw(S+d,S,2*i-2)),prod(L(d,i),pw(S+d*(i-1),S,i-2))))
    return gap(thresh,cost1)>0 and gap(thresh,cost2)>0

def solve(data):
    if data!=[]:
        return ['invalid']
    rows=[[0,64,32,32],[48,96,192,192],[256,512,512,512],[320,1280,1280,1280],[1536,12288,24576,24576]]
    traces=[]
    for it in range(5):
        for b in range(4):
            S=rows[it][b]
            if S:
                if not mix(it+1,b,S):
                    return ['mixed-tail-fail',it+1,b,S]
                traces.append([it+1,b,S])
    srows=[[4,512],[5,1280],[7,7168],[8,16384],[10,40960],[11,45056]]
    for i,S in srows:
        if not scalar(i,S):
            return ['scalar-tail-fail',i,S]
    small=[]
    for d,cut in [[3,10],[4,9]]:
        for j in range(d+1,cut+d):
            z=(j+d-1)//d
            left=pw(2,d+1,j-2)
            if j>=cut:
                right=(1,2*d**z)
            else:
                p,r=j//d,j%d
                tot=plus(prod((d-r,1),L(d,p)),prod((r,1),L(d,p+1)))
                den=(j*j*(d-1)-r*(d-r))
                right=plus((1,1),neg(prod(tot,(d*(d-1),den))))
            if gap(left,right)>0:
                return ['shift-fail',d,j,left,right]
            small.append([d,j])
    return ['pass',traces,srows,small]
