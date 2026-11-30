def score(k, sizes, f, d):
    if k == 1:
        return sum(sizes)
    q = k // d
    r = k % d
    coeff = [1] + [0] * r
    within = 0
    for a in sizes:
        within += f[a][k]
        low = 1
        if q > 0:
            low = f[a][q]
        high = f[a][q+1]
        for b in range(r, 0, -1):
            coeff[b] = coeff[b] * low + coeff[b-1] * high
        coeff[0] = coeff[0] * low
    return within + coeff[r]

def parts(n, least, left):
    if left == 1:
        if n >= least:
            return [[n]]
        return []
    result = []
    for a in range(least, n // left + 1):
        for tail in parts(n-a, a, left-1):
            result.append([a] + tail)
    return result

def solve(data):
    d = data['d']
    nn = data['n']
    cap = data['partitions']
    f = [[0] * (nn+1) for a in range(nn+1)]
    for n in range(1, nn+1):
        sizes = [n//d] * (d-n%d) + [(n//d)+1] * (n%d)
        f[n][1]=n
        for k in range(2,n+1):
            f[n][k] = score(k,sizes,f,d)
    L = [0,0]
    V = [0,0,0]
    for n in range(2,nn+1):
        L.append(f[n][n-1])
        if n>=3:
            V.append(f[n][n-2])
    for t in range(2,nn):
        if L[t+1]>2*L[t] or V[t+1]>L[t]*L[t]:
            return ['failure-growth',t]
        if t+2<=nn and V[t+2]>3*L[t]*L[t]:
            return ['failure-second',t]
    for n in range(d+2,nn+1):
        s=(n-2)//d+1
        r=(n-2)%d
        if r==d-1:
            v=V[s+1]+r*L[s+1]*L[s]
        else:
            v=(r+2)*(r+1)*L[s]*L[s]//2
        if v!=V[n] or v<L[n-1]:
            return ['failure-recurrence',n]
    cells = 0
    for n in range(3,cap+1):
        for a in parts(n,0,d):
            if a[-1] < n:
                for k in [n-1,n-2]:
                    x=score(k,a,f,d)
                    if x>f[n][k]:
                        return ['failure-claim',d,n,k,a,x,f[n][k]]
                    cells+=1
    return {'d':d,'L_V_checked_through':nn,'all_partition_max_n':cap,'split_target_cells':cells,'status':'pass'}
