def tabulate(top):
    rows = []
    for n in range(top + 1):
        if n < 2:
            rows.append([0,0,0,0,0])
        else:
            a, b, c = n // 3, (n + 1) // 3, (n + 2) // 3
            ra, rb, rc = rows[a], rows[b], rows[c]
            product = a * b * c
            a3,a4 = ra[0],ra[1]
            b3,b4 = rb[0],rb[1]
            c3,c4 = rc[0],rc[1]
            r3 = ra[0] + rb[0] + rc[0] + product
            r4 = ra[1] + rb[1] + rc[1] + product * (n - 3) // 2
            pair33 = a3 * b3
            pair44 = a4 * b4
            pair34 = a3 * b4 + a4 * b3
            r10 = ra[2] + rb[2] + rc[2] + pair33 * c4 + pair34 * c3
            r11 = ra[3] + rb[3] + rc[3] + pair44 * c3 + pair34 * c4
            r12 = ra[4] + rb[4] + rc[4] + pair44 * c4
            rows.append([r3,r4,r10,r11,r12])
    return rows


def check_splits(low, high):
    rows = tabulate((8 * (high + 3) - 1) // 5)
    counts = [0,0,0]
    minima = [None,None,None]
    points = [None,None,None]
    for s in range(low, high + 1):
        old_min = rows[s]
        new_min = rows[s+1]
        for x in range(s + 2, (8 * (s + 3) - 1) // 5 + 1):
            old_max = rows[x]
            new_max = rows[x-1]
            like3 = new_min[0] * new_max[0] - old_min[0] * old_max[0]
            like4 = new_min[1] * new_max[1] - old_min[1] * old_max[1]
            mixed = new_min[0] * new_max[1] + new_min[1] * new_max[0] - old_min[0] * old_max[1] - old_min[1] * old_max[0]
            if min(like3, like4, mixed) < 0:
                return {"pass":False,"where":[s,x],"pair_coefficients":[like3,like4,mixed]}
            gains = [old_min[1] * like3 + old_min[0] * mixed, old_min[0] * like4 + old_min[1] * mixed, old_min[1] * like4]
            for j in range(3):
                if j < 2 or (s >= 4 and 7 * x < 8 * (s + 4)):
                    value = gains[j] + new_min[j+2] + new_max[j+2] - old_min[j+2] - old_max[j+2]
                    if value < 0:
                        return {"pass":False,"where":[s,x],"width":10+j,"gain":value}
                    counts[j] = counts[j] + 1
                    if minima[j] is None or value < minima[j]:
                        minima[j] = value
                        points[j] = [s,x]
    return {"pass":True,"counts":counts,"minima":minima,"points":points}


def check_constant(s):
    p = (s - 3) ** 6
    q = (s + 2) ** 2 * s ** 4
    if 324 * p <= 130 * q:
        return {"pass":False,"reason":"mixed coefficient slope"}
    denominator = 18 * s ** 6
    numerator = min(18 * (9 * p - 8 * q), 288 * p - 260 * q, 216 * p - 202 * q)
    left = numerator * (s - 3) ** 4
    right = denominator * s ** 4
    difference = left * (15 * s) ** 8 - 32 * (8 * s + 44) ** 8 * right
    return {"pass":difference>0,"margin_numerator":difference,"crossing_lower_num":left,"crossing_lower_den":right}


def solve(data):
    if type(data) is not list or len(data) != 3:
        return {"pass":False,"invalid":True}
    job, low, high = data
    if type(low) is not int or type(high) is not int or type(job) is not str:
        return {"pass":False,"invalid":True}
    if job == "constant" and low == 512 and high == 512:
        return check_constant(low)
    if job == "splits" and 3 <= low and low <= high and high <= 511:
        return check_splits(low, high)
    return {"pass":False,"invalid":True}
