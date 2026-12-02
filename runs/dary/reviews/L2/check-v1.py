def pair(t, d):
    pairs = t * (t - 1) // 2
    triples = t * (t - 1) * (t - 2) // 6
    return [pairs, triples - max(t - d, 0) * (t - 2)]


def star_cell(zone, u, v):
    if zone == 0:
        m = u + 2
        d = m + v + 1
    if zone == 1:
        d = u + 3
        m = d
    if zone == 2:
        r = u + 1
        d = 2 * r + 1 + v
        m = d + r
    a, b = pair(m - 1, d)
    f, g = pair(m, d)
    c, e = pair(m + 1, d)
    k = f * f - a * c
    h = g * g - b * e
    mixed = 2 * f * g - a * e - b * c
    return [k, h, f * mixed - g * k, f * e - g * c]


def choose(n,k):
    v = 1
    for i in range(k):
        v = v * (n - i) // (i + 1)
    return v


def solve(data):
    if type(data) is not list or len(data) != 3:
        return ["invalid"]
    zone, col, sign = data
    if type(zone) is not int or type(col) is not int or type(sign) is not int:
        return ["invalid"]
    if zone < 0 or zone > 2 or col < 0 or col > 3 or (sign != 1 and sign != -1):
        return ["invalid"]
    size = 8
    points = []
    for u in range(size):
        row = []
        for v in range(size):
            row.append(sign * star_cell(zone, u, v)[col])
        points.append(row)
    nonzero = 0
    total = 0
    lowest = 0
    for i in range(size):
        for j in range(size):
            coeff = 0
            for u in range(i+1):
                for v in range(j+1):
                    coeff += (-1)**(i-u+j-v) * choose(i,u) * choose(j,v) * points[u][v]
            lowest = min(coeff, lowest)
            total += coeff
            if coeff != 0:
                nonzero += 1
    return [zone, col, sign, lowest >= 0, lowest, nonzero, total]
