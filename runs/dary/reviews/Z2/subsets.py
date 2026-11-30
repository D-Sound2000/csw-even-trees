def assemble(child_codes):
    live = []
    for code in child_codes:
        if code != "":
            live.append(code)
    if len(live) == 0:
        return ""
    if len(live) == 1:
        return live[0]
    out = "("
    for code in sorted(live):
        out = out + code
    return out + ")"


def restricted_even(n, start, deleted):
    if n == 0:
        return ""
    if n == 1:
        if deleted & (1 << start):
            return ""
        return "*"
    parts = [n // 3, (n + 1) // 3, (n + 2) // 3]
    children = []
    pos = start
    for part in parts:
        children.append(restricted_even(part, pos, deleted))
        pos += part
    return assemble(children)


def restricted_join(parts, deleted):
    children = []
    pos = 0
    for part in parts:
        children.append(restricted_even(part,pos,deleted))
        pos += part
    return assemble(children)


def literal_count(parts, k):
    n = sum(parts)
    if n == k:
        deletions = [0]
    else:
        deletions = []
        for i in range(n):
            if k == n - 1:
                deletions.append(1 << i)
            else:
                for j in range(i):
                    deletions.append((1 << i) + (1 << j))
    target = restricted_even(k,0,0)
    success = 0
    for mask in deletions:
        if restricted_join(parts,mask) == target:
            success += 1
    return [success,len(deletions)]


def solve(data):
    if type(data) is not list or len(data) != 3:
        return {"valid":False}
    answers = []
    for case in data:
        if type(case) is not list or len(case) != 3:
            return {"valid":False}
        s,x,k = case
        if type(s) is not int or type(x) is not int or type(k) is not int:
            return {"valid":False}
        n = 2*s+x
        if s < 1 or x < s+2 or k < 2 or n > 18 or n-k not in (0,1,2):
            return {"valid":False}
        before = literal_count([s,s,x],k)
        after = literal_count([s+1,s,x-1],k)
        answers.append({"width":k,"before":before,"after":after,"gain":after[0]-before[0]})
    return {"valid":True,"results":answers}
