def solve(rows):
    if type(rows) is not list or len(rows) != 360:
        return {"valid":False}
    seen = []
    totals = [0,0]
    ties = [0,0]
    for row in rows:
        if type(row) is not dict or len(row) != 6 or row["valid"] is not True:
            return {"valid":False}
        p,s,cap = row["p"],row["s"],row["cap"]
        counts,zero = row["cases"],row["ties"]
        if type(p) is not int or type(s) is not int or type(cap) is not int or type(counts) is not int or type(zero) is not int:
            return {"valid":False}
        if (p,s) in seen:
            return {"valid":False}
        seen.append((p,s))
        if p == 9 and p <= s < 288:
            i = 0
        elif p == 27 and p <= s < 108:
            i = 1
        else:
            return {"valid":False}
        if (2*p-1)*cap >= 2*(p+1)*(p+s) or (2*p-1)*(cap+1)<2*(p+1)*(p+s):
            return {"valid":False}
        delta = cap-s
        if counts != (delta+1)*(delta+2)-6 or zero < 0 or zero > counts:
            return {"valid":False}
        totals[i] = totals[i]+counts
        ties[i] = ties[i]+zero
    return {"valid":True,"packets":len(seen),"comparisons_by_p":totals,"ties_by_p":ties,"total":sum(totals)}
