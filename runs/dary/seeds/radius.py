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
    d,i=data["d"],data["p"]
    s=2*i
    L=constant(d,i)
    for a in range(30):
        margin=sub(smul(i*i,power(rat(s-i,s),2*i-2)),mul(L,power(rat(s+i-1,s),i-2)))
        noncarry=smul(i*i,power(rat(s+d,d*s),2*i-2))
        part1=mul(rat(i*i,2),power(rat(s+d,s),2*i-2))
        part2=mul(L,power(rat(s+d*(i-1),s),i-2))
        carry=mul(rat(1,d**(2*i-2)),add(part1,part2))
        if less(noncarry,margin) and less(carry,margin): return {"d":d,"p":i,"S":s}
        s=2*s
    return {"incomplete":True}
