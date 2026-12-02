def solve(S):
    # Each candidate lower coefficient has denominator 18*S^6.
    low=(S-3)**6
    high=(S+2)**2*S**4
    pair3=18*(9*low-8*high)
    pair4=18*16*low-260*high
    mixed=9*24*low-202*high
    coeff=min(pair3,pair4,mixed)
    num=coeff*(S-3)**4
    den=18*S**10
    # (t+4)/(3s) ≤ (8S+44)/(15S).
    lhs=num*(15*S)**8
    rhs=32*(8*S+44)**8*den
    return {"S":S,"proof_margin_positive":lhs>rhs,"squared_ratios_valid":8*S+44<15*S,"mixed_monotone":36*9*low>130*high,"cross_lower_numerator":num,"cross_lower_denominator":den,"excess_after_clearing":lhs-rhs}
