def solve(data):
    if type(data) is not dict:
        return {"verdict": "reject", "class": "invalid_encoding"}
    if len(data) != 3 or "exponent" not in data or "bases" not in data or "rhs" not in data:
        return {"verdict": "reject", "class": "invalid_encoding"}
    exponent = data["exponent"]
    bases = data["bases"]
    rhs = data["rhs"]
    if type(exponent) is not int or type(rhs) is not int or type(bases) is not list:
        return {"verdict": "reject", "class": "invalid_encoding"}
    for base in bases:
        if type(base) is not int:
            return {"verdict": "reject", "class": "invalid_encoding"}
    count = len(bases)
    if exponent <= 2 or rhs <= 0 or count < 2:
        return {"verdict": "reject", "class": "outside_domain"}
    for base in bases:
        if base <= 0:
            return {"verdict": "reject", "class": "outside_domain"}
    terms = []
    total = 0
    for base in bases:
        term = base ** exponent
        terms = terms + [term]
        total = total + term
    target = rhs ** exponent
    verdict = "reject"
    status = "unequal_powers"
    if total == target:
        status = "satisfies_lower_bound"
        if count < exponent:
            status = "counterexample"
            verdict = "accept"
    return {"verdict": verdict, "class": status, "exponent": exponent, "count": count,
            "terms": terms, "sum": total, "target": target}
