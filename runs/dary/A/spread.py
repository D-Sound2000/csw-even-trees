def value(d, n, k, memo):
    if k == 0:
        return 1
    if k > n:
        return 0
    if k == 1:
        return n
    if k == n:
        return 1
    key = (n,k)
    if key in memo:
        return memo[key]
    a = n // d
    r = n % d
    part = [a] * (d-r) + [a+1] * r
    ans = score(d,part,k,memo)
    memo[key] = ans
    return ans

def score(d,part,k,memo):
    if k == 1:
        return sum(part)
    m = k // d
    b = k % d
    within = 0
    coeff = [1] + [0]*b
    for x in part:
        within += value(d,x,k,memo)
        u = value(d,x,m,memo)
        v = value(d,x,m+1,memo) if b else 0
        for j in range(b,0,-1):
            coeff[j] = coeff[j]*u + coeff[j-1]*v
        coeff[0] = coeff[0]*u
    return within + coeff[b]

def partitions(parts,n,low,prefix,out):
    if parts == 1:
        if n >= low:
            out.append(prefix+[n])
        return
    for a in range(low,n//parts+1):
        partitions(parts-1,n-a,a,prefix+[a],out)

def solve(data):
    d,xlow,xhi,gaps,jlow,jhi=data
    memo={}
    bad=[]
    tests=0
    for j in range(jlow,jhi+1):
        for x in range(xlow,xhi+1):
            for gap in gaps:
                y=x+gap
                old=value(d,x,j,memo)*value(d,y,j+1,memo)+value(d,x,j+1,memo)*value(d,y,j,memo)
                new=value(d,x+1,j,memo)*value(d,y-1,j+1,memo)+value(d,x+1,j+1,memo)*value(d,y-1,j,memo)
                if new<old and len(bad)<5:
                    bad.append([j,x,y,old,new])
                tests+=1
    return {"bad":bad,"tests":tests}
