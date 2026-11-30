def find_triple(target, largest):
    powers = [n ** 5 for n in range(largest + 1)]
    inverse = {}
    for base in range(1, largest + 1):
        inverse[powers[base]] = base
    for a in range(1, largest + 1):
        for b in range(a, largest + 1):
            c = inverse.get(target - powers[a] - powers[b], 0)
            if c >= b:
                return [a, b, c]
    return None


def oracle(target, largest):
    for a in range(1, largest + 1):
        for b in range(a, largest + 1):
            for c in range(b, largest + 1):
                if a ** 5 + b ** 5 + c ** 5 == target:
                    return [a, b, c]
    return None


def solve(data):
    largest = data["largest"]
    hits = 0
    checked = 0
    for target in range(data["first"], data["last"] + 1):
        reduced = find_triple(target, largest)
        direct = oracle(target, largest)
        if reduced != direct:
            return {"mismatch": target, "reduced": reduced, "direct": direct}
        if direct:
            hits += 1
        checked += 1
    return {"targets_checked": checked, "representable": hits, "mismatches": 0}
