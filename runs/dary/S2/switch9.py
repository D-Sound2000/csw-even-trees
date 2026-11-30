def nondecreasing_vectors(width,maximum,lower,buf,out):
    if len(buf)==width:
        out.append(buf)
        return
    for value in range(lower,maximum+1):
        nondecreasing_vectors(width,maximum,value,buf+[value],out)

def signatures(h,vals,reverse):
    total={}
    for mask in range(512):
        row=[0,0,0]
        col=[0,0,0]
        selected=[]
        for ix in range(9):
            if mask&(1<<ix):
                row[ix//3]=row[ix//3]+1
                col[ix%3]=col[ix%3]+1
                selected.append(vals[ix])
        if len(selected)!=h:
            continue
        gain=(1 if max(col)-min(col)<=1 else 0)-(1 if max(row)-min(row)<=1 else 0)
        if gain!=0:
            key=tuple(sorted(selected))
            total[key]=total.get(key,0)+gain
    levels=sorted(set(vals))
    masks=[]
    for key in total:
        if total[key]!=0:
            eligible=[]
            for t in levels:
                if reverse:
                    eligible.append(sum([x<=t for x in key]))
                else:
                    eligible.append(sum([x>=t for x in key]))
            masks.append([total[key],eligible])
    return [levels,masks]

def examine(h,vals,reverse):
    levels,terms=signatures(h,vals,reverse)
    tests=[]
    nondecreasing_vectors(h,len(levels)-1,0,[],tests)
    positives=0
    for v in tests:
        delta=0
        for coeff,eligible in terms:
            weight=1
            for j in range(h):
                ix=v[j] if reverse else v[h-1-j]
                weight*=max(0,eligible[ix]-j)
            delta+=coeff*weight
        if delta<0:
            return ['negative',h,vals,reverse,v,levels,delta]
        if delta>0:
            positives+=1
    return [len(tests),positives]

def solve(data):
    gap1,gap2,r1,h,rev,r2lo,r2hi=data
    total=0
    tests=0
    positive=0
    for r2 in range(r2lo,r2hi+1):
        for r3 in range(3):
            if gap1==0 and r2<r1:
                continue
            if gap2==0 and r3<r2:
                continue
            os=0
            vals=[]
            for a,r in [[0,r1],[gap1,r2],[gap1+gap2,r3]]:
                for c in range(3):
                    vals.append(a+(1 if (c-os)%3<r else 0))
                os+=r
            out=examine(h,vals,rev)
            if len(out)!=2:
                return out
            total+=1
            tests+=out[0]
            positive+=out[1]
    return [total,tests,positive]
