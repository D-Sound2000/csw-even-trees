def count(j,n,cache):
    if j > n:
        return 0
    if j == 0:
        return 1
    if j == 1:
        return n
    key = (j,n)
    if key in cache:
        return cache[key]
    v = [n//3, (n+1)//3, (n+2)//3]
    low = j//3
    r = j%3
    c = count(j,v[0],cache)+count(j,v[1],cache)+count(j,v[2],cache)
    if r == 0:
        c += count(low,v[0],cache)*count(low,v[1],cache)*count(low,v[2],cache)
    else:
        odd = low+1 if r == 1 else low
        common = low if r == 1 else low+1
        for pos in range(3):
            c += count(odd,v[pos],cache)*count(common,v[(pos+1)%3],cache)*count(common,v[(pos+2)%3],cache)
    cache[key] = c
    return c


def shape(n,first,mask):
    if n == 0:
        return ""
    if n == 1:
        return "L" if mask & (1<<first) else ""
    child=[]
    for a in [n//3,(n+1)//3,(n+2)//3]:
        z=shape(a,first,mask)
        if z!="":
            child.append(z)
        first+=a
    if len(child)==0:
        return ""
    if len(child)==1:
        return child[0]
    term="("
    for z in sorted(child):
        term=term+z
    return term+")"


def solve(data):
    if type(data) is not list or len(data)!=2:
        return ["invalid"]
    j,n=data
    if type(j) is not int or type(n) is not int or not (1<=j<=n<=10):
        return ["invalid"]
    target=shape(j,0,2**j-1)
    expected=0
    for mask in range(1,2**n):
        if shape(n,0,mask)==target:
            expected+=1
    actual=count(j,n,{})
    if actual!=expected:
        return ["incorrect count",j,n,actual,expected]
    return [j,n,expected]
