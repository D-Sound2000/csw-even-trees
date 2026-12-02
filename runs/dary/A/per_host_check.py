def solve(data):
    # Vertices are supplied in topological order. U[t][s] counts even s-targets
    # in arbitrary host t. The recurrence allocates two target-child sizes as
    # slots; multiply and extract the desired number assigned to the larger size.
    d,n,branches,cells=data['d'],data['n'],data['branches'],data['cells']
    U=[]
    for children in branches:
        if not children:
            U.append([1,1]+[0]*(n-1))
            continue
        row=[1,sum([U[v][1] for v in children])]
        for s in range(2,n+1):
            q=s//d
            r=s%d
            ways=[1]+[0]*r
            for v in children:
                for t in range(r,0,-1):
                    ways[t]=ways[t]*U[v][q]+ways[t-1]*U[v][q+1]
                ways[0]=ways[0]*U[v][q]
            cross=ways[r] if q==0 or len(children)==d else 0
            row.append(cross+sum([U[v][s] for v in children]))
        U.append(row)
    fails=[]
    for h,literal in cells:
        if U[h][1:]!=literal[1:]:
            fails.append([h,U[h],literal])
    return {"d":d,"n":n,"hosts":len(cells),"cells":n*len(cells),"masks":data["masks"],"fails":fails}
