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


def root_profile(rows, d, p, capacities):
    coeff = [1]+[0]*d
    used = 0
    for n in capacities:
        for b in range(used+1,-1,-1):
            add = 0
            if b > 0:
                add = rows[p+1][n]*coeff[b-1]
            coeff[b] = rows[p][n]*coeff[b]+add
        used += 1
    return coeff


def solve(data):
    if type(data) is not list or len(data) != 4:
        return {"input":"invalid"}
    for item in data:
        if type(item) is not int:
            return {"input":"invalid"}
    d,p,s,x = data
    if d < 12 or d > 13 or p != 3 or s <= p or x < d*p or x > 60 or x <= s+1:
        return {"input":"invalid"}
    if x*(p*(d-1)-1) >= (p+1)*(d-1)*(s+p):
        return {"input":"outside compact cutoff"}
    rows = rows_through(d,d*(p+1),x)
    checked = 0
    strict = 0
    within_positive = 0
    equal_static_max = 0
    for shape in range(3):
        sizes = [s,x]
        for i in range(d-2):
            if shape == 0:
                sizes.append(x)
            elif shape == 1:
                sizes.append(s)
            else:
                sizes.append(s+i*(x-s)//(d-3))
        before = root_profile(rows,d,p,sizes)
        if sizes[2] == x:
            equal_static_max += 1
        sizes[0] = s+1
        sizes[1] = x-1
        after = root_profile(rows,d,p,sizes)
        for b in range(d+1):
            k = d*p+b
            lost = rows[k][x]-rows[k][x-1]+rows[k][s]-rows[k][s+1]
            gain = after[b]-before[b]
            checked += 1
            if lost > 0:
                within_positive += 1
            if gain < lost:
                return {"error":"transfer","residue":b,"shape":shape,"surplus":gain-lost}
            if gain > lost:
                strict += 1
    return {"direct_root_coefficients":checked,"strict_net_gains":strict,
            "positive_within_costs":within_positive,"static_equal_to_maximum":equal_static_max}
