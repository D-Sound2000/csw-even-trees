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
    d,n=data["d"],data["n"]
    memo={}
    vectors=[]
    if "parts" in data:
        vectors=data["parts"]
    else:
        partitions(d,n,0,[],vectors)
    nchecks=0
    ties=0
    losses=0
    wins=[]
    vals=[]
    for k in range(data["lo"],data["hi"]+1):
        ref=value(d,n,k,memo)
        row=[]
        for v in vectors:
            if v[-1]==n:
                continue
            x=score(d,v,k,memo)
            nchecks+=1
            if x>ref:
                wins.append([k,v,x,ref])
                if len(wins)>=5:
                    return {"wins":wins,"checks":nchecks,"complete":False}
            if x==ref:
                ties+=1
            if x<ref:
                losses+=1
            if data["details"]:
                row.append([v,x])
        if data["details"]:
            vals.append([k,ref,row])
    return {"wins":wins,"checks":nchecks,"ties":ties,"losses":losses,"complete":True,"scores":vals}
