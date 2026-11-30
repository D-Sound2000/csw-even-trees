def rat(a,b):
    x,y=abs(a),abs(b)
    while y:
        x,y=y,x%y
    if b<0:
        x=-x
    return [a//x,b//x]

def mul(u,v):
    return rat(u[0]*v[0],u[1]*v[1])

def sub(u,v):
    return rat(u[0]*v[1]-v[0]*u[1],u[1]*v[1])

def smul(c,v):
    return rat(c*v[0],v[1])

def add(u,v):
    return rat(u[0]*v[1]+v[0]*u[1],u[1]*v[1])

def power(u,h):
    return rat(u[0]**h,u[1]**h)

def less(u,v):
    return u[0]*v[1]<v[0]*u[1]

def constant(d,j):
    scale=d**(j-1)
    b=j%d
    return rat((scale-1)*(j*j*(d-1)-b*(d-b)),scale*(d-1))

def envelope(d,i,s):
    return mul(constant(d,i),power(rat(s+i,s),i-2))

def solve(data):
    d,k=data['d'],data['k']
    if d<3 or k<=2*d:
        return {'error':'requires d>=3 and k>2d'}
    p,b=k//d,k%d
    z=p+1 if b else p
    s=2*(p+1)
    for trial in range(data['doublings']):
        eta=power(rat(s-p-1,s),p+1)
        eta2=power(eta,2)
        lp=envelope(d,p,s)
        lh=envelope(d,p+1,s)
        choices=[]
        if d-b>=2:
            choices.append(sub(smul(p*p,eta2),lp))
        if b>=2:
            choices.append(sub(smul((p+1)*(p+1),eta2),lh))
        if b and d-b:
            raw=sub(smul(2*p*(p+1),eta2),add(lp,lh))
            choices.append(mul(rat(1,2),raw))
        c=choices[0]
        for value in choices:
            if less(value,c):
                c=value
        R=rat(z*(d-1),p*(d-1)-1)
        ray=mul(R,rat(s+p,s))
        parent=mul(mul(envelope(d,k,s),rat(1,d**k-d)),power(ray,k-2))
        cross=mul(c,power(eta,d-2))
        if (b==0 or less(lh,smul(3*p*(p+1),eta2))) and less(parent,cross):
            upper=(R[0]*(s-1+p)-1)//R[1]
            # when p<=minimum<S and x<R(minimum+p), one slot <=S-1, others <=upper
            return {'d':d,'k':k,'smallest_branch_cutoff':s,'max_unchecked_child':upper,'max_remainder_total':s-1+(d-1)*upper,'doublings':trial}
        s=2*s
    return {'incomplete':'doubling budget reached'}
