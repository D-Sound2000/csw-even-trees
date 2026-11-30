def profile(cell,a,b,u,v,c):
    rows=[]
    for row in cell:
        triple=0
        for m in range(8):
            bits=[m%2,(m//2)%2,m//4]
            if sum(bits)==c:
                term=1
                for j in range(3):
                    val=b[row[j]] if bits[j] else a[row[j]]
                    term=term*val*val
                triple+=term
        R=0
        S=0
        for t in row:
            z=(a[t]**(3-c))*(b[t]**c)
            R+=z*u[t]
            S+=z*v[t]
        rows.append([triple,R,S])
    total=0
    for i in range(3):
        j=(i+1)%3
        k=(i+2)%3
        total+=rows[i][0]*(rows[j][1]*rows[k][2]+rows[j][2]*rows[k][1])
    return total


def solve(data):
    nxt=data[0]
    tests=0
    for epoch in range(data[1]):
        items=[]
        for j in range(3):
            nxt=(nxt*48271)%2147483647
            items.append(nxt%21)
        items=sorted(items)
        mats=[]
        pos=0
        for cap in items:
            row=[]
            for j in range(3):
                row.append(cap//3+(1 if ((j-pos)%3)<cap%3 else 0))
            mats.append(row)
            pos=(pos+cap%3)%3
        cols=[[mats[j][i] for j in range(3)] for i in range(3)]
        fun=[]
        for h in range(4):
            vals=[1]
            for t in range(7):
                nxt=(nxt*48271)%2147483647
                v=vals[-1]*(1+nxt%4)+((nxt//10)%2)
                vals.append(v)
            fun.append(vals)
        for c in range(4):
            before=profile(mats,fun[0],fun[1],fun[2],fun[3],c)
            after=profile(cols,fun[0],fun[1],fun[2],fun[3],c)
            if after<before:
                return {'failure':[items,mats,c,fun,before,after],'tests':tests}
            tests+=1
    return {'tests':tests,'end':nxt}
