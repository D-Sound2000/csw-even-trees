# Exact finite arithmetic for the binary-tree proof.
def solve(data):
    if data != {"certificate": "CSW-251"}:
        return {"passed": False, "reason": "unexpected input"}
    f = [[0]*9 for row in range(99)]
    for n in range(1,99):
        f[n][1] = n
        a = n//2
        b = n-a
        for k in range(2,min(8,n)+1):
            p = k//2
            q = k-p
            v = f[a][k]+f[b][k]+f[a][p]*f[b][q]
            if p != q:
                v += f[a][q]*f[b][p]
            f[n][k] = v
    failures = []
    columns = []
    for j in range(2,8):
        count = 0
        where = 0
        num = 0
        den = 1
        for n in range(j,2*j*j):
            base = f[n][j]*f[n+1][j+1]
            gap = n*(base-f[n+1][j]*f[n][j+1])
            if base <= 0 or 2*gap < base:
                failures.append([j,n])
            if count == 0 or gap*den < num*base:
                where,num,den = n,gap,base
            count += 1
        x,y = num,den
        while y:
            x,y = y,x%y
        columns.append([j,count,where,num//x,den//x])
    return {"passed":len(failures)==0, "columns":columns, "failures":failures}

