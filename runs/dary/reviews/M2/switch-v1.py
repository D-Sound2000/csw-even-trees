def census(a,k):
    layout=[0]*9
    p=0
    for row in range(3):
        q,r=a[row]//3,a[row]%3
        for col in range(3):
            layout[3*row+col]=q+(1 if (col-p)%3<r else 0)
        p+=r
    return layout

def signatures(cells,k,neg):
    # Enumerate ordered indices i1 < ... < ik. Signed host occupancy depends only on this set.
    result={}
    pick=list(range(k))
    while True:
        rows=[0,0,0]
        cols=[0,0,0]
        for ix in pick:
            rows[ix//3]=rows[ix//3]+1
            cols[ix%3]=cols[ix%3]+1
        if k==3:
            old=min(rows)==1 or max(rows)==3
            new=min(cols)==1 or max(cols)==3
        else:
            old=max(rows)==2 and min(rows)==1
            new=max(cols)==2 and min(cols)==1
        if new!=old:
            key=tuple(sorted([(-cells[x] if neg else cells[x]) for x in pick]))
            result[key]=result.get(key,0)+(1 if new else -1)
        ix=k-1
        while ix>=0 and pick[ix]==9-k+ix:
            ix-=1
        if ix>=0:
            n=pick[:ix]+list(range(pick[ix]+1,pick[ix]+k-ix+1))
            pick=n
        else:
            break
    return result

def assess(cells,k,reverse):
    sig=signatures(cells,k,reverse)
    levels=sorted(set([(-x if reverse else x) for x in cells]))
    idx={}
    for j in range(len(levels)):
        idx[levels[j]]=j
    types=[]
    for a in sig:
        if sig[a]:
            types.append([sig[a],[idx[v] for v in a]])
    # Count bijections in ascending order of selected cell capacity.
    # Each assigns one distinct threshold occurrence that does not exceed this cell.
    powers=[0]*k
    tested=0
    strict=0
    while True:
        freq=[0]*len(levels)
        for v in powers:
            for u in range(v,len(levels)):
                freq[u]=freq[u]+1
        delta=0
        for wt,slots in types:
            ways=wt
            for i in range(k):
                ways*=max(0,freq[slots[i]]-i)
            delta+=ways
        if delta<0:
            return ['fail',cells,k,reverse,powers,delta]
        tested+=1
        if delta>0:
            strict+=1
        ix=k-1
        while ix>=0 and powers[ix]==len(levels)-1:
            ix-=1
        if ix<0:
            return [tested,strict]
        new=powers[ix]+1
        for j in range(ix,k):
            powers[j]=new

def solve(data):
    if type(data) is not list or len(data)!=5 or not all([type(x) is int and 0<=x<3 for x in data]):
        return ['invalid']
    g,h,r,s,mode=data
    layouts=0
    checks=0
    positive=0
    for last in range(3):
        a=[r,3*g+s,3*(g+h)+last]
        if a!=sorted(a):
            continue
        v=assess(census(a,3),3 if mode==0 else 4,mode==2)
        if len(v)!=2:
            return v
        layouts+=1
        checks+=v[0]
        positive+=v[1]
    return ['pass',mode,layouts,checks,positive]
