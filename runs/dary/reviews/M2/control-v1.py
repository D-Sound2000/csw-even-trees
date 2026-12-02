def even(d,leaves):
    if leaves==1:
        return []
    if leaves<=d:
        return [[] for k in range(leaves)]
    q,r=leaves//d,leaves%d
    return [even(d,q) for k in range(d-r)]+[even(d,q+1) for k in range(r)]

def induced(tree,mask,pos):
    if tree==[]:
        return ['L' if mask&(1<<pos) else '',pos+1]
    out=[]
    for branch in tree:
        shape,pos=induced(branch,mask,pos)
        if shape:
            out.append(shape)
    if not out:
        return ['',pos]
    if len(out)==1:
        return [out[0],pos]
    shape='('
    for part in sorted(out):
        shape+=part
    return [shape+')',pos]

def counts(d,n):
    tree=even(d,n)
    targets={}
    for k in range(1,n+1):
        targets[induced(even(d,k),(1<<k)-1,0)[0]]=k
    result=[0]*(n+1)
    for mask in range(1,1<<n):
        shape=induced(tree,mask,0)[0]
        if shape in targets:
            k=targets[shape]
            result[k]=result[k]+1
    return result

def solve(data):
    if data!=[]:
        return ['invalid']
    a=counts(3,6)
    b=counts(3,7)
    c=counts(3,3)
    e=counts(3,4)
    if 2*a[4]!=(6-3)*a[3] or [b[3],b[4]]!=[13,24] or 2*b[4]>=(7-3)*b[3]:
        return ['incidence-fail',a,b]
    if 3*(c[2]*e[3]-c[3]*e[2])!=0:
        return ['tp-boundary-fail',c,e]
    return ['pass',a,b,c,e]
