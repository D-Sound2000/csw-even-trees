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


def solve(data):
    if type(data) is not list or len(data)!=1 or type(data[0]) is not int or not (8<=data[0]<=23):
        return ["invalid"]
    j=data[0]
    limit=15*(j+2)
    memo={}
    f=[]
    g=[]
    for y in range(limit+1):
        f.append(count(j,y,memo))
        g.append(count(j+1,y,memo))
    one=[]
    endpoint=[]
    for s in range(j+1,13*(j+1)+1):
        x=s
        while (6*j-1)*x < 2*(3*j+1)*(s+j+2):
            if len(one)==0:
                aa=f[s+1]*f[x]*(6*s)*1000000
                ab=f[s]*f[x+1]*(6*s+1)*1000001
                ba=f[s+1]*g[x]*(6*s)*1000000
                bb=f[s]*g[x+1]*(6*s+1)*1000001
                if aa>=ab and ba<bb:
                    one=[s,x,aa-ab,ba-bb]
            if len(endpoint)==0 and x+1<=3*j:
                old=2*1000000*f[x]*g[s]-1000001*g[x]*f[s]
                true=2*1000000*f[x+1]*g[s]-1000001*g[x+1]*f[s]
                if old>=0 and true<0:
                    endpoint=[s,x,old,true]
            x+=1
    return [j,one,endpoint]
