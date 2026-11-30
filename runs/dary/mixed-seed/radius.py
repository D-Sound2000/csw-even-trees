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


def normalized(i,l,s):
    low=smul(i*l,power(rat(s-max(i,l),s),i+l-2))
    ei=mul(constant(3,i),power(rat(s+i-1,s),max(0,i-2)))
    el=mul(constant(3,l),power(rat(s+l-1,s),max(0,l-2)))
    return sub(low,mul(rat(1,2),add(ei,el)))

def solve(data):
    j=data['j']
    b=data['b']
    k=3*j+b
    if j==1 and b==0: return {'j':j,'b':b,'exact_scalar_base':True}
    s=4*(j+1)
    for a in range(40):
        good=True
        total=[0,1]
        count=0
        for a1 in range(2):
            for a2 in range(2):
                a3=b-a1-a2
                if 0<=a3<=1:
                    i,l,h=j+a1,j+a2,j+a3
                    B=normalized(i,l,s)
                    if B[0]<=0:good=False
                    term=mul(B,power(rat(s-3*h,3*s),h))
                    total=add(total,term)
                    count+=1
        parent=mul(mul(rat(count,3**k-3),constant(3,k)),power(rat(s+k-1,s),k-2))
        if good and less(parent,total):return {'j':j,'b':b,'S':s}
        s=2*s
    return {'incomplete':[j,b]}
