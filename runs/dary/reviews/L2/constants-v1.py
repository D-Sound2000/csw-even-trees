def solve(d):
    if type(d) is not int or d < 4:
        return ["invalid"]
    checks = []
    for p in [2, 3, 4]:
        checks.append(d * (p - 1) >= 2 * (128 * (p + 1)**3 + p))
    checks.append(d**2 - 4*d + 1 >= 0)
    checks.append(100*(3*d+1) >= 298*(d+1))
    checks.append(1000*d <= 1001*(d-1))
    checks.append(149*10*4*(d-1) >= 1001*5*d)
    checks.append(1152*1000 < d*d)
    checks.append(5000*d < 1001*(5*d-6))
    checks.append(100*(2*d-2) <= 202*(d-6))
    checks.append(2*(2*d-6) >= 4*509)
    # Test (1/1000) + [1001/(1000*3) + 1001/(1000*509)
    # + (61/10)*(302/100)/509] / (1-1/509**2) < 39/100.
    den = 1000*3*509
    num = 1001*509 + 1001*3 + 61*302*3
    checks.append(num*509**2*1000 < 389*den*(509**2-1))
    checks.append(1334*511 < 1340*510)
    checks.append(200*d-134*(d+1) >= 65*d)
    return [d, checks]
