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


def solve(data):
    rhs = data["rhs"]
    largest = data["largest"]
    triple = find_triple(rhs ** 5 - largest ** 5, largest)
    if triple:
        return {"exponent": 5, "bases": triple + [largest], "rhs": rhs}
    return None
