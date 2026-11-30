def next_row(low, high, cap, width):
    f = [0] * (cap + 1)
    g = [0] * (cap + 1)
    h = [0] * (cap + 1)
    for n in range(width, cap + 1):
        a = n // 3
        b = (n + 1) // 3
        c = (n + 2) // 3
        u = low[a]
        v = low[b]
        w = low[c]
        A = high[a]
        B = high[b]
        C = high[c]
        f[n] = f[a] + f[b] + f[c] + u*v*w
        g[n] = g[a] + g[b] + g[c] + A*v*w + u*B*w + u*v*C
        h[n] = h[a] + h[b] + h[c] + A*B*w + A*v*C + u*B*C
    return [f,g,h]

def solve(data):
    if type(data) is not list or len(data) != 2:
        return {"valid":False}
    p,s = data
    if type(p) is not int or type(s) is not int or p not in [9,27]:
        return {"valid":False}
    threshold = 288 if p == 9 else 108
    if s < p or s >= threshold:
        return {"valid":False}
    cap = (2*(p+1)*(p+s)-1)//(2*p-1)
    low = list(range(cap+1))
    high = [0]*(cap+1)
    for n in range(1,cap+1):
        high[n] = n*(n-1)//2
    width = 1
    while width < p:
        width *= 3
        curves = next_row(low,high,cap,width)
        low,high = curves[0],curves[1]
    targets = next_row(low,high,cap,3*p)
    count = 0
    zeros = 0
    for x in range(s+2,cap+1):
        # Coefficients of z^e in the inward change of the two moving branches.
        d0 = low[s+1]*low[x-1] - low[s]*low[x]
        d2 = high[s+1]*high[x-1] - high[s]*high[x]
        d1 = (low[s+1]*high[x-1] + high[s+1]*low[x-1]
              - low[s]*high[x] - high[s]*low[x])
        off1 = targets[1][s+1]-targets[1][s]+targets[1][x-1]-targets[1][x]
        off2 = targets[2][s+1]-targets[2][s]+targets[2][x-1]-targets[2][x]
        for m in range(s,x+1):
            diff1 = off1 + low[m]*d1 + high[m]*d0
            diff2 = off2 + low[m]*d2 + high[m]*d1
            if diff1 < 0 or diff2 < 0:
                return {"valid":True,"failed":[p,s,m,x,diff1,diff2]}
            if diff1 == 0:
                zeros += 1
            if diff2 == 0:
                zeros += 1
            count += 2
    return {"valid":True,"p":p,"s":s,"cap":cap,"cases":count,"ties":zeros}
