def perm3(a,b,c):
    return [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]

def choices(c):
    a=[]
    for mask in range(8):
        h=[j for j in range(3) if mask&(1<<j)]
        if len(h)==c:
            a.append(h)
    return a

def coeff(ranks,cache):
    ranks=tuple(sorted(ranks))
    if ranks in cache:
        return cache[ranks]
    d={0:1}
    for r in ranks:
        e={}
        for k in d:
            v=d[k]
            for j in range(r+1):
                z=k+16**j
                e[z]=e.get(z,0)+v
        d=e
    cache[ranks]=d
    return d

def solve(data):
    u,v,a,h,beta=data
    cache={}
    cacheF={}
    sext=perm3(0,1,2)
    us=choices(u)
    vs=choices(v)
    diff={}
    for i,j,k in sext:
        if i<h: continue
        old=coeff([i]*a+[j]*(u+beta)+[k]*(v+beta),cache)
        fr=coeff([j,k],cacheF)
        den=len(us)*len(vs)
        for t in old:
            for b in fr:
                key=t*65536+b
                diff[key]=diff.get(key,0)-den*old[t]*fr[b]
        fr=coeff([i,i],cacheF)
        for U in us:
            for V in vs:
                new=coeff([i]*(a+2*beta)+U+V,cache)
                for t in new:
                    for b in fr:
                        key=t*65536+b
                        diff[key]=diff.get(key,0)+new[t]*fr[b]
    neg=0
    lower=0
    wit=None
    for z in diff:
        if diff[z]<0:
            neg+=1
            if diff[z]<lower:
                lower=diff[z]
                wit=z
    return {"state":data,"terms":len(diff),"negative":neg,"least":lower,"witness":wit}
