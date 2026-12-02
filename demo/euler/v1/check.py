def solve(data):
    if type(data) is not dict:
        return {"verdict": "reject", "reason": "malformed object"}
    if len(data) != 3 or "exponent" not in data or "rhs" not in data or "bases" not in data:
        return {"verdict": "reject", "reason": "malformed fields"}
    exponent = data["exponent"]
    rhs = data["rhs"]
    bases = data["bases"]
    if type(exponent) is not int:
        return {"verdict": "reject", "reason": "malformed exponent"}
    if type(rhs) is not int:
        return {"verdict": "reject", "reason": "malformed right base"}
    if type(bases) is not list:
        return {"verdict": "reject", "reason": "malformed summands"}
    for base in bases:
        if type(base) is not int:
            return {"verdict": "reject", "reason": "malformed left base"}
    if exponent <= 2 or rhs <= 0 or len(bases) < 2:
        return {"verdict": "reject", "reason": "outside conjecture domain"}
    for base in bases:
        if base <= 0:
            return {"verdict": "reject", "reason": "nonpositive left base"}
    powers = []
    total = 0
    for base in bases:
        power = base ** exponent
        powers.append(power)
        total += power
    target = rhs ** exponent
    verdict = "reject"
    reason = "unequal powers"
    if total == target:
        if len(bases) < exponent:
            verdict = "accept"
            reason = "identity violates lower bound"
        else:
            reason = "identity satisfies lower bound"
    return {"verdict": verdict, "reason": reason, "components": powers, "lhs": total, "rhs_power": target, "count": len(bases), "exponent": exponent}
