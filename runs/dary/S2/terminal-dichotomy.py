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

def solve(data):
    j,sl,sh=data
    end=sh+j+5
    cache={}
    a=[value(3,t,j,cache) for t in range(end+1)]
    b=[value(3,t,j+1,cache) for t in range(end+1)]
    fails=0
    first=[]
    classes=[0,0,0]
    for s in range(sl,sh+1):
        for x in range(s,min(end-1,s+j+3)+1):
            if 2*(x+1)<=5*j:
                classes[0]=classes[0]+1
                continue
            if s<=j:
                fails+=1
                if len(first)<10:
                    first.append([s,x,'unsupported'])
                continue
            grow=True
            for lower in [a,b]:
                for upper in [a,b]:
                    if 1000*lower[s+1]*upper[x]<=1001*lower[s]*upper[x+1]:
                        grow=False
            if grow:
                classes[1]=classes[1]+1
                continue
            rat=100*b[x+1]*a[s]<199*b[s]*a[x+1]
            cap=x+1<=3*j or 3*s>2*(x+1)
            if rat and cap:
                classes[2]=classes[2]+1
                continue
            fails+=1
            if len(first)<10:
                first.append([s,x,int(rat),int(cap)])
    return [j,sl,sh,classes,fails,first]
