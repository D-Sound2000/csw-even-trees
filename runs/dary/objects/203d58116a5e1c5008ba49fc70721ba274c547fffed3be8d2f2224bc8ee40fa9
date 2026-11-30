def choose(n, k):
    if k < 0 or k > n:
        return 0
    v = 1
    for a in range(1, min(k, n-k)+1):
        v = v*(n+1-a)//a
    return v


def crossing(rows, d, j, n):
    small = n//d
    high_slots = n%d
    p = j//d
    b = j%d
    answer = 0
    for marked_high in range(max(0, b+high_slots-d), min(b,high_slots)+1):
        marked_low = b-marked_high
        a = choose(high_slots,marked_high) * choose(d-high_slots,marked_low)
        value = a * rows[p+1][small+1]**marked_high
        value = value * rows[p][small+1]**(high_slots-marked_high)
        value = value * rows[p+1][small]**marked_low
        value = value * rows[p][small]**(d-high_slots-marked_low)
        answer += value
    return answer


def rows_through(d, jmax, nmax):
    rows = [[1]*(nmax+1), list(range(nmax+1))]
    for j in range(2,jmax+1):
        rows.append([0]*(nmax+1))
        for n in range(j,nmax+1):
            q = n//d
            r = n%d
            contained = (d-r)*rows[j][q] + r*rows[j][q+1]
            rows[j][n] = contained+crossing(rows,d,j,n)
    return rows


def solve(data):
    if type(data) is not list or len(data) != 3:
        return {"input":"invalid"}
    for v in data:
        if type(v) is not int:
            return {"input":"invalid"}
    d, last_width, last_q = data
    if d < 4 or d > 13 or last_width < d or last_width > 2*d or last_q < last_width or last_q > 40:
        return {"input":"invalid"}

    rows = rows_through(d,last_width+1,last_q+1)
    cells = 0
    zero = 0
    boundary = 0
    mixed = 0
    positive = 0
    for j in range(d,last_width+1):
        for q in range(1,last_q+1):
            for u in (j,j+1):
                for v in (j,j+1):
                    lower = crossing(rows,d,v,d*q-1)
                    center = crossing(rows,d,v,d*q)
                    upper = crossing(rows,d,v,d*q+1)
                    am = rows[u][q]-rows[u][q-1]
                    ap = rows[u][q+1]-rows[u][q]
                    slack = am*(upper-center)+ap*(center-lower)-d*rows[u][q]*(upper-2*center+lower)
                    if slack < 0:
                        return {"error":"carry","cell":[d,j,q,u,v,slack]}
                    cells += 1
                    if q < u:
                        zero += 1
                    if q == u:
                        boundary += 1
                    if u != v:
                        mixed += 1
                    if slack > 0:
                        positive += 1

    # Strict weighted-sampling control. J=2, q=1 and a single slot has capacity two.
    den = choose(d-1,2)+2*(d-1)
    num = choose(d-1,3)+2*choose(d-1,2)
    tilt_slack = (d-2)*(d+1)*den - d*3*num
    if tilt_slack <= 0:
        return {"error":"negative control lost"}

    # Independent integer cross-products for the tight controlling constants at d=12.
    factorial = 1
    for i in range(1,13):
        factorial *= i
    tail_den = 12**12*11
    error_ok = 50000*32*12*(13*tail_den+2*factorial) < factorial*tail_den
    j3 = 10001*33*114*12*10 < 10000*20*110*11*19
    j2a = 10001*(21*17+40)*10 < 10000*20*11*19
    j2b = 10001*(21*14-20)*10 < 10000*20*8*19
    j1 = 10001*143*(6*6*24+1)*100 < 10000*131*120*4*197
    static_ok = 3*2**27 >= 400 and 85*5 > 132*3
    if not (error_ok and j3 and j2a and j2b and j1 and static_ok):
        return {"error":"terminal constant"}
    return {"arity":d,"ordered_carry_checks":cells,"zero_support":zero,"on_support_boundary":boundary,
            "independent_mixed_choices":mixed,"strict_carry":positive,"weighted_control_slack":tilt_slack,
            "terminal_constants":6}
