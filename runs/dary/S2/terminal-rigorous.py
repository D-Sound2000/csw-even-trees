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
    j,sl,sh,scale=data
    err=1000000
    stop=(2*(scale*j+1)*(sh+j+2)-1)//(2*scale*j-1)
    cache={}
    a=[value(3,t,j,cache) for t in range(stop+2)]
    b=[value(3,t,j+1,cache) for t in range(stop+2)]
    bad=0
    first=[]
    hits=[0,0,0,0]
    for s in range(sl,sh+1):
        end=(2*(scale*j+1)*(s+j+2)-1)//(2*scale*j-1)
        for x in range(s,end+1):
            if 2*(x+1)<=5*j:
                hits[0]=hits[0]+1
                continue
            if s<=j:
                bad+=1
                if len(first)<10:
                    first.append([s,x,'unsupported'])
                continue
            grow=True
            for lower in [a,b]:
                for upper in [a,b]:
                    if err*lower[s+1]*upper[x]*(2*scale*s)<(err+1)*lower[s]*upper[x+1]*(2*scale*s+1):
                        grow=False
            if grow:
                hits[1]=hits[1]+1
                continue
            ratio=(err+1)*b[x+1]*a[s]
            den=err*a[x+1]*b[s]
            if ratio<=2*den and x+1<=3*j:
                hits[2]=hits[2]+1
                continue
            gap=(scale*(6*s-4*(x+1)))//3+2
            if ratio<2*den and 6*s>=4*(x+1) and gap>=2:
                # 1+g*z+g(g-1)z²/2+g(g-1)(g-2)z³/6
                h=s+1
                credit=6*h*h*h+6*gap*j*h*h+3*gap*(gap-1)*j*j*h+gap*(gap-1)*(gap-2)*j*j*j
                if credit*(2*den-ratio)>=24*den*h*h*h:
                    hits[3]=hits[3]+1
                    continue
            bad+=1
            if len(first)<10:
                first.append([s,x,int(ratio<2*den),gap])
    return [j,sl,sh,scale,hits,bad,first]
