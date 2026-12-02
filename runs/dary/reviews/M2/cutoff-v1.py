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

def solve(data):
    if type(data) is not list or len(data)!=6 or not all([type(x) is int for x in data]):
        return ['invalid']
    d,k,S,x,n,iterations=data
    if d<3 or k<=2*d or S<=1:
        return ['invalid']
    p,b=k//d,k%d
    top=p+(1 if b else 0)
    if S!=2*(p+1)*2**iterations or (x+1)*(p*(d-1)-1)<top*(d-1)*(S-1+p) or x*(p*(d-1)-1)>=top*(d-1)*(S-1+p) or n!=S-1+(d-1)*x:
        return ['finite-box-fail',data]
    eta=pw(S-p-1,S,p+1)
    eta2=prod(eta,eta)
    z=frac(top*(d-1)*(S+p),(p*(d-1)-1)*S)
    upper=prod(prod(L(d,k),pw(S+k,S,k-2)),prod(pw(z[0],z[1],k-2),(1,d**k-d)))
    for u in range(p,p+2):
        for v in range(u,p+2):
            hi=(1 if u>p else 0)+(1 if v>p else 0)
            if hi>b or 2-hi>d-b:
                continue
            eu=prod(L(d,u),pw(S+u,S,u-2))
            ev=prod(L(d,v),pw(S+v,S,v-2))
            c=plus(prod((u*v,1),eta2),neg(prod((1,2),plus(eu,ev))))
            lower=prod(c,pw(eta[0],eta[1],d-2))
            if gap(lower,upper)<=0 or (u!=v and gap(prod((3*u*v,1),eta2),ev)<=0):
                return ['kernel-fail',u,v,data]
    return ['pass',data]
