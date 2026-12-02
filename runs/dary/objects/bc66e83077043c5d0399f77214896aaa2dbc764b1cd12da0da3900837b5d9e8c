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


def category(j,s,x,cols):
    if 2*(x+1)<=5*j:
        return 0
    if s<=j:
        return 4
    strong = True
    for c1 in cols:
        for c2 in cols:
            if c1[s+1]*c2[x]*(6*s)*1000000 < c1[s]*c2[x+1]*(6*s+1)*1000001:
                strong = False
    if strong:
        return 1
    f,g = cols
    denom = 1000000*f[x+1]*g[s]
    numer = 1000001*g[x+1]*f[s]
    if denom == 0:
        return 4
    gap = 2*denom-numer
    if gap>=0 and x+1<=3*j:
        return 2
    d = 6*s-4*(x+1)+2
    if d>=2 and gap>0:
        q = s+1
        scaled = 6*q**3+6*d*j*q**2+3*d*(d-1)*j*j*q+d*(d-1)*(d-2)*j**3
        if scaled*gap >= 24*q**3*denom:
            return 3
    return 4


def solve(data):
    if type(data) is not list or len(data)!=3:
        return ["invalid"]
    for e in data:
        if type(e) is not int:
            return ["invalid"]
    j,a,b = data
    if not (8<=j<=23 and j<=a<=b<=13*(j+1)):
        return ["invalid"]
    cap=2*(3*j+1)*(b+j+2)//(6*j-1)+1
    memo={}
    f=[]
    g=[]
    for t in range(cap+1):
        f.append(count(j,t,memo))
        g.append(count(j+1,t,memo))
    histogram=[0,0,0,0,0]
    for s in range(a,b+1):
        x=s
        while (6*j-1)*x < 2*(3*j+1)*(s+j+2):
            h=category(j,s,x,[f,g])
            histogram[h]=histogram[h]+1
            if h==4:
                return ["failure",j,s,x]
            x+=1
    return [j,a,b,histogram]
