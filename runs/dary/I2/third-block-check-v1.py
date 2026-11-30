def multiply(coeffs, a, b):
    out = [0]*(len(coeffs)+1)
    for j in range(len(coeffs)):
        out[j] = out[j]+a*coeffs[j]
        out[j+1] = b*coeffs[j]
    return out


def solve(data):
    if type(data) is not dict or len(data)!=1 or "d" not in data:
        return {"error":"input"}
    d = data["d"]
    if type(d) is not int or d<4 or d>60:
        return {"error":"arity"}
    A = [0,0]
    B = [0,0]
    table = [[0]*(d+1),[0]*(d+1)]
    for n in range(2,62):
        q,r = n//d,n%d
        branches = [q]*(d-r)+[q+1]*r
        # e3 of the balanced branch sizes, via a truncated product.
        e1,e2,e3 = 0,0,0
        for t in branches:
            e3 = e3+t*e2
            e2 = e2+t*e1
            e1 = e1+t
        A.append(n*(n-1)//2)
        B.append((d-r)*B[q]+r*B[q+1]+e3)
        row = [0]*(d+1)
        if n>=2*d+1:
            p = [1]
            for t in branches:
                p = multiply(p,A[t],B[t])
            for j in range(1,min(d,n-2*d)+1):
                row[j] = p[j]+(d-r)*table[q][j]+r*table[q+1][j]
        table.append(row)
    checked_pairs = 0
    checked_scores = 0
    smallest_positive_size = None
    for s in range(2,30):
        if 2*s+3>=2*d+1:
            midprod = [1]
            for i in range(d-2):
                midprod = multiply(midprod,A[s],B[s])
            # zero pad so any of b,b-1,b-2, for 1<=b<=d, is safe to index.
            midprod = [0,0]+midprod+[0,0]
        for x in range(s+2,2*s+4):
            if x>d:
                low = A[s+1]*A[x-1]-A[s]*A[x]
                mid = A[s+1]*B[x-1]+B[s+1]*A[x-1]-A[s]*B[x]-B[s]*A[x]
                high = B[s+1]*B[x-1]-B[s]*B[x]
                if min(low,mid,high)<0:
                    return {"failed_kernel":[d,s,x,low,mid,high]}
                checked_pairs += 1
                for b in range(1,min(d,x-2*d)+1):
                    crossing = midprod[b+2]*low+midprod[b+1]*mid+midprod[b]*high
                    gain = crossing+table[s+1][b]-table[s][b]+table[x-1][b]-table[x][b]
                    if gain<0:
                        return {"failed_transfer":[d,s,x,b,gain]}
                    if smallest_positive_size is None or gain<smallest_positive_size:
                        smallest_positive_size = gain
                    checked_scores += 1
    return {"d":d,"kernel_pairs":checked_pairs,"with_possible_loss":checked_scores,"least_tested_gain":smallest_positive_size}
