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

def scatter(part):
    cols=[[],[],[]]
    start=0
    rows=[]
    for v in part:
        row=[]
        for i in range(3):
            val=v//3+(1 if (i-start)%3<v%3 else 0)
            row.append(val)
            cols[i].append(val)
        rows.append(row)
        start=(start+v%3)%3
    return [rows,cols]
def hist(k,rows,memo,lookup):
    p,b=k//3,k%3
    if p<3:
        return []
    parts=[]
    result=[0]*10
    for row in rows:
        key=tuple(sorted(row))
        prof=lookup.get(key,{})
        for h in [p,p+1,k]:
            if h not in prof:
                one=sum([value(3,x,h,memo) for x in row])
                prof[h]=[one,score(3,row,h,memo)-one]
        lookup[key]=prof
        result[1]=result[1]+prof[k][0]
        result[3]=result[3]+prof[k][1]
        parts.append(prof)
    for mask in range(8):
        ex=[(mask>>i)%2 for i in range(3)]
        if sum(ex)!=b:
            continue
        ways=[1,0,0,0]
        for i in range(3):
            one,three=parts[i][p+ex[i]]
            for j in range(3,0,-1):
                ways[j]=ways[j]*one+ways[j-1]*three
            ways[0]=ways[0]*one
        for j in range(4):
            result[3+2*j]=result[3+2*j]+ways[j]
    return result
def solve(data):
    parts=data["parts"]
    ks=data["ks"]
    memo={}
    lookup={}
    count=[0,0,0,0]
    lowest=[None,None,None,None]
    first=[None,None,None,None]
    total=0
    for a in parts:
        rows,cols=scatter(a)
        for k in ks:
            old=hist(k,rows,memo,lookup)
            new=hist(k,cols,memo,lookup)
            total+=1
            for z in range(4):
                i=3+2*z
                if old[i]>new[i]:
                    count[z]+=1
                    if first[z] is None:first[z]=[a,k,old,new]
                if old[i]>0:
                    num=new[i]-old[i]
                    den=old[i]
                    last=lowest[z]
                    if last is None or last[0]*den>last[1]*num:
                        lowest[z]=[num,den,a,k]
    return {"tests":total,"counts":count,"first":first,"lowest":lowest}
