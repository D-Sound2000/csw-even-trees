def profile(j, t, cache):
    if j == 0:
        return 1
    if j == 1:
        return t
    if j > t:
        return 0
    if j == 2:
        return t*(t-1)//2
    key = (j,t)
    if key in cache:
        return cache[key]
    children = [t//3, (t+1)//3, (t+2)//3]
    answer = rootscore(j, children, cache)
    cache[key] = answer
    return answer

def rootscore(j, caps, cache):
    ans = 0
    for q in caps:
        ans += profile(j,q,cache)
    b = j%3
    for i in range(2):
        for l in range(2):
            h = b-i-l
            if 0 <= h and h <= 1:
                ans += profile(j//3+i,caps[0],cache)*profile(j//3+l,caps[1],cache)*profile(j//3+h,caps[2],cache)
    return ans

def solve(data):
    if type(data) is not list or len(data) != 2:
        return ['invalid']
    widths, vectors = data
    if widths != [5,23]:
        return ['invalid']
    totals = []
    tails = []
    for p in range(5,24):
        hits = 0
        for s in range(p,64*p):
            # Strict rational bound x < R(s+p): count consecutive integer choices above s+1.
            num = 2*(p+1)*(s+p)
            denom = 2*p-1
            hits += (num+denom-1)//denom - (s+2)
        totals.append(hits)
        ed = 64*(2*p-1)
        en = 2*p+194
        an, ad = en*101*(64+p), ed*100*64
        bn, bd = en*(p+1)*64*p, ed*(63*p-1)
        if not (0 < an < 16*ad and 0 < bn < 32*bd):
            return ['undefined',p]
        # For rho=1/u and M=1/v, condition is (2u-1)*v*2**p >= 1.
        un, ud = (16*ad-an)**16,(16*ad)**16
        vn, vd = (32*bd-bn)**32,(32*bd)**32
        if (2*un-ud)*vn*2**p < ud*vd:
            return ['tail failed',p]
        tails.append(p)
    if sum(totals) != 1117462:
        return ['incomplete',totals]
    sampled = 0
    cache = {}
    for v in vectors:
        if type(v) is not list or len(v)!=4:
            return ['invalid']
        for component in v:
            if type(component) is not int:
                return ['invalid']
        p,s,m,x = v
        if not (5<=p<=23 and p<=s and s<=m<=x and s+2<=x):
            return ['invalid']
        for k in [3*p+1,3*p+2]:
            old = rootscore(k,[s,m,x],cache)
            new = rootscore(k,[s+1,m,x-1],cache)
            if new<old and old>profile(k,s+m+x,cache):
                return ['sample failed',v,k]
            sampled += 1
    return ['passed',totals,sum(totals),len(tails),sampled]
