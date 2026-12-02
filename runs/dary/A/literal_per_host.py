def add_shapes(remain,minid,chosen,d,sizes,branches,indices):
    if remain==0:
        if len(chosen)>=2:
            indices[tuple(chosen)] = len(branches)
            branches.append(chosen)
            sizes.append(sum([sizes[i] for i in chosen]))
        return
    if len(chosen)>=d:
        return
    for v in range(minid,len(sizes)):
        if sizes[v]>remain:
            break
        if sizes[v]==remain and len(chosen)==0:
            break
        add_shapes(remain-sizes[v],v,chosen+[v],d,sizes,branches,indices)

def prune(host,mask,branches,sizes,indices,cache):
    if mask==0:
        return -1
    if host==0:
        return 0
    key=(host,mask)
    if key in cache:
        return cache[key]
    kept=[]
    code=mask
    for child in branches[host]:
        mod=2**sizes[child]
        image=prune(child,code%mod,branches,sizes,indices,cache)
        if image>=0:
            kept.append(image)
        code=code//mod
    if len(kept)==1:
        out=kept[0]
    else:
        out=indices[tuple(sorted(kept))]
    if len(cache)<3000:
        cache[key]=out
    return out

def solve(data):
    n,d=data["n"],data["d"]
    sizes=[1]
    branches=[[]]
    indices={():0}
    for j in range(2,n+1):
        add_shapes(j,0,[],d,sizes,branches,indices)
    even=[-1,0]
    for j in range(2,n+1):
        width=min(j,d)
        parts=[0]*width
        for leaf in range(j):
            i=leaf%width
            parts[i]=parts[i]+1
        even.append(indices[tuple(sorted([even[s] for s in parts]))])
    cache={}
    maxima={}
    trials=0
    hosts=0
    maskn=0
    cells=[]
    ix=-1
    for h in range(len(sizes)):
        if sizes[h]!=n:
            continue
        ix+=1
        if ix < data["start"] or ix >= data["stop"]:
            continue
        hosts+=1
        kcts=[0]*(n+1)
        for mask in range(1,2**n):
            image=prune(h,mask,branches,sizes,indices,cache)
            s=sizes[image]
            if image==even[s]:
                kcts[s]=kcts[s]+1
            maskn+=1
        cells.append([h,kcts])
        kids=branches[h]
        v=tuple(sorted([sizes[c] for c in kids]))
        padded=(0,)*(d-len(v))+v
        for k in range(1,n+1):
            key=(k,padded)
            maxima[key]=max(kcts[k],maxima.get(key,0))
            trials+=1
    results=[]
    for key in sorted(maxima):
        k,part=key
        results.append([k,list(part),maxima[key]])
    return {"n":n,"d":d,"host_shapes":hosts,"masks":maskn,"host_target_cells":trials,"maxima":results,"cells":cells,"branches":branches}
