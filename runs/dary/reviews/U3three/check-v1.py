def prodpol(left,right):
    arr=[0]*(len(left)+len(right)-1)
    for a in range(len(left)):
        for b in range(len(right)):
            arr[a+b]=arr[a+b]+left[a]*right[b]
    return arr

def count(d,j,n,db):
    if j==0:
        return 1
    if n<j:
        return 0
    if j==1:
        return n
    key=(d,j,n)
    if key in db:
        return db[key]
    a=n//d
    r=n%d
    p=j//d
    c=j%d
    z=[1]
    inn=0
    for b in range(d):
        v=a
        if b<r:
            v=v+1
        inn=inn+count(d,j,v,db)
        z=prodpol(z,[count(d,p,v,db),count(d,p+1,v,db)])
    value=z[c]+inn
    db[key]=value
    return value

def pair(d,j,n,db):
    return [count(d,j,n,db),count(d,j+1,n,db)]

def locals(d,j,n,db):
    center=pair(d,j,n,db)
    sq=prodpol(center,center)
    cross=prodpol(pair(d,j,n-1,db),pair(d,j,n+1,db))
    determinant=[sq[i]-cross[i] for i in range(3)]
    if min(determinant)<0:
        return -1
    mult=[1]
    for i in range(d-2):
        cap=n//d
        if i+1<n%d:
            cap=cap+1
        mult=prodpol(mult,pair(d,j,cap,db))
    paid=prodpol(mult,determinant)
    for b in range(d+1):
        k=d*j+b
        loss=count(d,k,n+1,db)+count(d,k,n-1,db)-2*count(d,k,n,db)
        if loss<0 or paid[b]<loss:
            return -2
    return d+1

def solve(data):
    if type(data) is not list or len(data)!=3:
        return ['malformed']
    d,j,hosts=data
    if type(d) is not int or type(j) is not int or type(hosts) is not list:
        return ['malformed']
    if not (4<=d<=12 and 1<=j<=20 and 1<=len(hosts)<=24):
        return ['malformed']
    db={}
    checks=0
    for n in hosts:
        if type(n) is not int or n<1 or n>150:
            return ['malformed']
        status=locals(d,j,n,db)
        if status<0:
            return ['failed',d,j,n,status]
        checks=checks+status
    old=count(4,13,14,db)
    changed=count(4,13,13,db)
    optimum=count(4,13,16,db)
    if not (changed<old and old<optimum):
        return ['adversarial-failure',old,changed,optimum]
    return ['pass',d,j,len(hosts),checks,[old,changed,optimum]]
