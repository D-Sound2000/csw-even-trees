def choose2(n):
    return n*(n-1)//2


def solve(data):
    bound = data["smallest_branch_limit"]
    max_x = 2*bound + 3
    star = [0, 0]
    target = [0, 0]
    for n in range(2, max_x+2):
        a = n//3
        b = (n+1)//3
        c = (n+2)//3
        star.append(star[a]+star[b]+star[c]+a*b*c)
        span = star[a]*choose2(b)*choose2(c) + choose2(a)*star[b]*choose2(c) + choose2(a)*choose2(b)*star[c]
        target.append(target[a]+target[b]+target[c]+span)
    pairs = 0
    triples = 0
    negatives = 0
    gain_min = None
    minima_by_s = []
    for s in range(2,bound+1):
        min_s = None
        for x in range(s+2,2*s+4):
            delta = x-s-1
            mixed = choose2(x-1)*(star[s+1]-star[s]) - (x-1)*star[s] + s*star[x-1] - (star[x]-star[x-1])*choose2(s)
            product_change = delta*s*(x-1)//2
            loss = (target[x]-target[x-1])-(target[s+1]-target[s])
            pairs += 1
            if mixed < 0:
                negatives += 1
            for m in range(s,x+1):
                gain = star[m]*product_change+choose2(m)*mixed-loss
                if gain < 0:
                    return {"failure":[s,m,x,gain]}
                if min_s is None or min_s > gain:
                    min_s = gain
                if gain_min is None or gain_min > gain:
                    gain_min = gain
                triples += 1
        minima_by_s.append(min_s)
    return {"smallest_branch_limit":bound,"pairs":pairs,"sorted_vectors":triples,"failures":0,"min_gain":gain_min,"negative_mixed":negatives,"minimum_gain_for_each_s":minima_by_s}
