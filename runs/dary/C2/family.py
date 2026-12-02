def choose2(n):
    return n*(n-1)//2


def solve(data):
    low = data["low"]
    high = data["high"]
    max_x = 2*high + 3
    star = [0,0]
    eight = [0,0]
    nine = [0,0]
    for n in range(2,max_x+2):
        a = n//3
        b = (n+1)//3
        c = (n+2)//3
        star.append(star[a]+star[b]+star[c]+a*b*c)
        span8 = choose2(a)*star[b]*star[c]+star[a]*choose2(b)*star[c]+star[a]*star[b]*choose2(c)
        eight.append(eight[a]+eight[b]+eight[c]+span8)
        nine.append(nine[a]+nine[b]+nine[c]+star[a]*star[b]*star[c])
    pairs = 0
    triples = 0
    minimum8 = None
    minimum9 = None
    for s in range(low,high+1):
        for x in range(s+2,2*s+4):
            us = star[s+1]-star[s]
            ux = star[x]-star[x-1]
            mixed = choose2(x-1)*us - (x-1)*star[s] + s*star[x-1] - ux*choose2(s)
            same = star[x-1]*us - ux*star[s]
            if mixed < 0 or same < 0:
                return {"failed_kernel":[s,x,mixed,same]}
            gain8 = star[s]*mixed + choose2(s)*same - (eight[x]-eight[x-1]) + (eight[s+1]-eight[s])
            gain9 = star[s]*same - (nine[x]-nine[x-1]) + (nine[s+1]-nine[s])
            if gain8 < 0 or gain9 < 0:
                return {"failed_transfer":[s,x,gain8,gain9]}
            if minimum8 is None or gain8 < minimum8:
                minimum8 = gain8
            if minimum9 is None or gain9 < minimum9:
                minimum9 = gain9
            pairs += 1
            triples += x-s+1
    return {"low":low,"high":high,"pairs":pairs,"triples_by_monotonicity":triples,"min8":minimum8,"min9":minimum9}
