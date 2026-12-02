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
    j,lo,hi,scale = data
    if scale != 3 or not (8<=j<=23 and j<=lo<=hi<=13*(j+1)):
        return ['invalid']
    cache = {}
    counts = [0,0,0,0]
    for s in range(lo,hi+1):
        x = s
        a, b = profile(j,s,cache),profile(j+1,s,cache)
        u, v = profile(j,s+1,cache),profile(j+1,s+1,cache)
        while x*(6*j-1) < 2*(3*j+1)*(s+j+2):
            if 2*(x+1) <= 5*j:
                kind = 0
            else:
                if b==0:
                    return ['bad support',j,s,x]
                c, d = profile(j,x,cache),profile(j+1,x,cache)
                e, f = profile(j,x+1,cache),profile(j+1,x+1,cache)
                left_n, left_d = u,a
                if a*v < u*b:
                    left_n,left_d = v,b
                right_n,right_d = e,c
                if c*f > e*d:
                    right_n,right_d = f,d
                if left_n*right_d*6000000*s >= right_n*left_d*1000001*(6*s+1):
                    kind = 1
                else:
                    rn,rd = 1000001*f*a,1000000*e*b
                    if rn<=2*rd and x+1<=3*j:
                        kind = 2
                    else:
                        L = 6*s-4*(x+1)+2
                        if rn>=2*rd or L<2:
                            return ['insufficient',j,s,x]
                        h = s+1
                        bound = h**3+L*j*h**2+(L*(L-1)//2)*j*j*h+(L*(L-1)*(L-2)//6)*j**3
                        if bound*(2*rd-rn)<4*rd*h**3:
                            return ['insufficient',j,s,x]
                        kind = 3
            counts[kind] = counts[kind]+1
            x += 1
    return [j,lo,hi,scale,counts,0,[]]
