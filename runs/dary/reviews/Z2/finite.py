def width_lists(limit):
    result = [[], []]
    for k in range(2, limit + 1):
        lo = k // 3
        hi = (k + 2) // 3
        options = []
        for i in range(lo, hi + 1):
            for j in range(lo, hi + 1):
                h = k - i - j
                if lo <= h and h <= hi:
                    options.append([i, j, h])
        result.append(options)
    return result


def score(tables, k, capacities, options):
    x, y, z = capacities
    left = tables[x]
    middle = tables[y]
    right = tables[z]
    value = left[k] + middle[k] + right[k]
    for i, j, h in options:
        value += left[i] * middle[j] * right[h]
    return value


def make_table(maxhost, maxwidth, options):
    result = []
    for n in range(maxhost + 1):
        row = [0] * (maxwidth + 1)
        row[0] = 1
        row[1] = n
        if n >= 2:
            a = n // 3
            capacities = [a, (n + 1) // 3, (n + 2) // 3]
            for k in range(2, min(n, maxwidth) + 1):
                row[k] = score(result, k, capacities, options[k])
        result.append(row)
    return result


def finite_boxes(low, high, kmin, kmax):
    options = width_lists(kmax)
    rows = make_table(high, kmax, options)
    checks = 0
    splits = 0
    for n in range(low, high + 1):
        for a in range(n // 3 + 1):
            for b in range(max(1, a), (n - a) // 2 + 1):
                c = n - a - b
                splits += 1
                for k in range(kmin, min(n, kmax) + 1):
                    value = score(rows, k, [a,b,c], options[k])
                    checks += 1
                    if value > rows[n][k]:
                        return {"pass": False, "split": [a,b,c], "target": k, "score": value, "even": rows[n][k]}
    return {"pass": True, "root_splits": splits, "comparisons": checks}


def pair_checks(low, high, mode):
    cap = (5 * (high + 1) + 1) // 2
    if mode == "terminal":
        cap = high + 16
    opts = width_lists(high + 1)
    rows = make_table(cap, high + 1, opts)
    pairs = 0
    adj = 0
    for k in range(low, high + 1):
        bound = (5 * (k + 1) + 1) // 2
        if mode == "terminal":
            bound = k + 16
        for host in range(bound + 1):
            f = rows[host][k]
            g = rows[host][k+1]
            if (f > 0) != (host >= k) or (g > 0) != (host >= k+1):
                return {"pass": False, "reason": "support", "where": [k,host]}
            if host < bound:
                after = rows[host + 1]
                adj += 1
                if after[k] < f or after[k+1] < g or f * after[k+1] < g * after[k]:
                    return {"pass": False, "reason": "adjacent", "where": [k,host]}
            for small in range(host - 1):
                pairs += 1
                u = rows[host-1]
                v = rows[small+1]
                old = rows[small]
                if u[k] * v[k] < f * old[k] or u[k+1] * v[k+1] < g * old[k+1]:
                    return {"pass": False, "reason": "diagonal", "where": [k,host,small]}
                if u[k+1] * v[k] + u[k] * v[k+1] < f * old[k+1] + g * old[k]:
                    return {"pass": False, "reason": "mixed", "where": [k,host,small]}
    return {"pass": True, "capacity_pairs": pairs, "adjacent_pairs": adj}


def solve(data):
    if type(data) is not list or len(data) != 5:
        return {"pass": False, "invalid": True}
    mode, low, high, start, end = data
    if type(mode) is not str or type(low) is not int or type(high) is not int or type(start) is not int or type(end) is not int:
        return {"pass": False, "invalid": True}
    if mode == "box" and 2 <= low and low <= high and high <= 60 and 2 <= start and start <= end and end <= high:
        return finite_boxes(low, high, start, end)
    if (mode == "base" or mode == "terminal") and 1 <= low and low <= high and high <= 32 and start == 0 and end == 0:
        return pair_checks(low, high, mode)
    return {"pass": False, "invalid": True}
