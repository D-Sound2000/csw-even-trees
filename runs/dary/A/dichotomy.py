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
    d,n,k=data
    memo={}
    vs=[]
    partitions(d,n,1,[],vs)
    vals={}
    for v in vs:
        vals[tuple(v)]=score(d,v,k,memo)
    failures=[]
    single_fails=[]
    checks=0
    merge=0
    midpoint=0
    for v in vs:
        if v[-1]-v[0]<=1:
            continue
        target=vals[tuple(v)]
        best_merge=-1
        best_center=-1
        for i in range(d):
            for j in range(i+1,d):
                if v[j]-v[i]<2:
                    continue
                s=v[i]+v[j]
                w=v[:]
                w[i]=s//2
                w[j]=s-s//2
                balanced=vals[tuple(sorted(w))]
                w[i]=0
                w[j]=s
                merged=sum([value(d,x,k,memo) for x in w])
                best_merge=max(best_merge,merged)
                best_center=max(best_center,balanced)
                if max(balanced,merged)<target and len(single_fails)<1:
                    single_fails.append([v,i,j,target,balanced,merged])
        if best_center<target and best_merge<target:
            for i in range(d):
                for j in range(i+1,d):
                    s=v[i]+v[j]
                    w=v[:]
                    w[i]=0
                    w[j]=s
                    best_merge=max(best_merge,sum([value(d,x,k,memo) for x in w]))
        if best_merge>=target:
            merge+=1
        if best_center>=target:
            midpoint+=1
        if best_merge<target and best_center<target and len(failures)<3:
            failures.append([v,target,best_center,best_merge])
        checks+=1
    return {"d":d,"k":k,"n":n,"vectors":checks,"failures":failures,"single_pair_fail":single_fails,"merge_ok":merge,"midpoint_ok":midpoint}
