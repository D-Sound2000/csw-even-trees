def row(d,k,n,memo):
    if k==0: return 1
    if k==1: return n
    if n<k: return 0
    if n==k: return 1
    key=(k,n)
    if key in memo: return memo[key]
    q=n//d
    r=n%d
    parts=[q+1]*r+[q]*(d-r)
    value=score(d,k,parts,memo)
    memo[key]=value
    return value

def score(d,k,parts,memo):
    j=k//d
    b=k%d
    coeff=[1]+[0]*b
    ins=0
    for n in parts:
        lo=row(d,j,n,memo)
        hi=row(d,j+1,n,memo)
        nxt=[0]*(b+1)
        for h in range(b+1):
            nxt[h]=coeff[h]*lo
            if h>0: nxt[h]=nxt[h]+coeff[h-1]*hi
        coeff=nxt
        ins=ins+row(d,k,n,memo)
    return ins+coeff[b]

def test(d,j,s,x,memo):
    if 2*(x+1)<=max(d,6)*j: return 1
    if s<=j: return -1
    f=row(d,j,s,memo)
    g=row(d,j+1,s,memo)
    fn=row(d,j,s+1,memo)
    gx=row(d,j+1,x,memo)
    gy=row(d,j+1,x+1,memo)
    y=(d-1)*d*s
    if 1000000*fn*gx*y>=1000001*f*gy*(y+1): return 2
    A=1000001*gy*f
    B=1000000*row(d,j,x+1,memo)*g
    if A<=2*B and x+1<=d*j: return 3
    D=1+(d-1)*(d*s-2*(x+1))
    h=s+1
    if D>=1 and 2*B>A:
        C=6*h**3+6*D*j*h**2+3*D*(D-1)*j*j*h+D*(D-1)*(D-2)*j**3
        if C*(2*B-A)>=24*h**3*B: return 4
    return -2

def solve(data):
    if type(data) is not list or len(data)!=4: return ['input-error']
    memo={}
    branches=[]
    for cell in data:
        if type(cell) is not list or len(cell)!=4: return ['input-error']
        d,j,s,x=cell
        if type(d) is not int or type(j) is not int or type(s) is not int or type(x) is not int: return ['input-error']
        if d<4 or d>11 or j<1 or s<j or x<s: return ['input-error']
        branches.append(test(d,j,s,x,{}))
    scores=[score(4,13,[1,1,1,13],memo),score(4,13,[1,1,2,12],memo),row(4,13,16,memo)]
    return [branches,scores,branches==[1,2,3,4] and scores==[1,0,256]]
