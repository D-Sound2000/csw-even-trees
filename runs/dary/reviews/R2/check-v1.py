def solve(data):
    if type(data) is not dict or data != {"ternary_remainder": 119} or type(data["ternary_remainder"]) is not int:
        return {"verdict": "invalid-input"}
    # The coefficient of z^j in (A+zB)^3 gives the root term for k=6+j.
    A = [0,0]
    B = [0,0]
    T = [[0,0],[0,0],[0,0]]
    for n in range(2,243):
        v = [n//3,(n+1)//3,(n+2)//3]
        a,b,c = v
        A.append(n*(n-1)//2)
        B.append(B[a]+B[b]+B[c]+a*b*c)
        polynomial = [1,0,0,0]
        for t in v:
            for j in range(3,0,-1):
                polynomial[j] = A[t]*polynomial[j]+B[t]*polynomial[j-1]
            polynomial[0] = A[t]*polynomial[0]
        for j in range(3):
            row = T[j]
            row.append(polynomial[j+1]+row[a]+row[b]+row[c])
    minima = [None,None,None]
    pairs = [0,0,0]
    for s in range(2,120):
        a,b = A[s],B[s]
        c,e = A[s+1],B[s+1]
        increments = [T[j][s+1]-T[j][s] for j in range(3)]
        for x in range(s+2,2*s+4):
            v,w = A[x-1],B[x-1]
            h,i = A[x],B[x]
            low = c*v-a*h
            mid = c*w+e*v-a*i-b*h
            high = e*w-b*i
            if min(low,mid,high)<0:
                return {"failed_pair":[s,x,low,mid,high]}
            gains = [b*low+a*mid,b*mid+a*high,b*high]
            for j in range(3):
                if j>0 or s<=29:
                    row = T[j]
                    value = gains[j]+increments[j]-row[x]+row[x-1]
                    if value<0:
                        return {"failed_score":[s,x,j+7,value]}
                    if minima[j] is None or value<minima[j]:
                        minima[j] = value
                    pairs[j] = pairs[j]+1
    return {"verdict":"accept","minima":minima,"root_pairs":pairs}
