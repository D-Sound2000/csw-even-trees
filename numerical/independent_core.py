def lca_piece(size, target, memo):
    if size < target:
        return 0
    a = size // 2
    b = size - a
    p = target // 2
    q = target - p
    value = count(a, p, memo) * count(b, q, memo)
    if p != q:
        value += count(a, q, memo) * count(b, p, memo)
    return value

def count(host, target, memo):
    if host < target:
        return 0
    if target == 1:
        return host
    if host == target:
        return 1
    key = (host, target)
    if key in memo:
        return memo[key]
    # At depth d, the nontrivial balanced blocks have two possible sizes.
    blocks = 1
    total = 0
    while (host + blocks - 1) // blocks >= target:
        small = host // blocks
        larger = host % blocks
        total += (blocks - larger) * lca_piece(small, target, memo)
        if larger:
            total += larger * lca_piece(small + 1, target, memo)
        blocks *= 2
    memo[key] = total
    return total

def reduce_pair(a, b):
    x = a
    y = b
    while y:
        x, y = y, x % y
    return [a // x, b // x]

def gap(n, j, memo):
    a = count(n, j, memo)
    b = count(n + 1, j + 1, memo)
    c = count(n, j + 1, memo)
    d = count(n + 1, j, memo)
    return [n * (a * b - c * d), a * b]

def certificate(memo):
    rows = []
    total = 0
    for j in range(2, 8):
        least = [8, 1]
        places = []
        for n in range(j, 2 * j * j):
            num, den = gap(n, j, memo)
            if 2 * num < den:
                return ["failed half-gap", n, j, num, den]
            cmp = num * least[1] - least[0] * den
            if cmp < 0:
                least = reduce_pair(num, den)
                places = [n]
            if cmp == 0:
                places.append(n)
        amt = 2 * j * j - j
        rows.append([j, amt, least, places])
        total += amt
    return {"comparisons":total, "columns_minima_and_all_minimizers":rows}

def solve(data):
    if data != {"task":"certificate"}:
        return ["invalid input"]
    return certificate({})
