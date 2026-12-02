# Tilted increment carry restoration for every d at least four

Fix d≥4 and the lower-column extremality and scalar log-concavity hypotheses in S2/cofinite-arities.md at a least failing target. For j=dp+b, p≥1, 0≤b<d, let u,v range independently over {j,j+1}. Write v=dp+c, 0≤c≤d. At carry m=dq, the crossing of profile v is Z_v=binom(d,c)F_p(q)^(d−c)F_(p+1)(q)^c. Write A=F_u(q), B_±=Δ±F_u(q), D_±=Δ±C_v(dq), W_C=D_+−D_−. We prove

B_−D_+ + B_+D_− ≥ d A W_C.

If A=0 this is immediate. Otherwise q≥u≥dp≥4, so both child states have positive counts. Let ℓ be p or p+1 with probabilities (d−c)/d and c/d. Writing δ_ℓ^±=Δ±F_ℓ(q)/F_ℓ(q), we have D_±=Z_v Eδ_ℓ^± because at a carry exactly one of d identical slots changes. Set a_−=u/(q+u−1), a_+=u/q. By clone and deletion at the relevant extremal widths, B_±/A≥a_± and ℓ/q≤δ_ℓ^+≤ℓ/(q+1−ℓ). Scalar LC gives

δ_ℓ^− ≥ δ_ℓ^+/(1+δ_ℓ^+) ≥ (1−ℓ/(q+1))δ_ℓ^+.

As d>a_−, the restoration holds if (d+a_+)Eδ_ℓ^−≥(d−a_−)Eδ_ℓ^+. It therefore suffices that the mean width tilted by δ_ℓ^+, namely E[ℓ δ_ℓ^+]/Eδ_ℓ^+, be at most

H(q)=(q+1)(a_−+a_+)/(d+a_+)
    =u·(q+1)/(dq+u)·(2q+u−1)/(q+u−1).

Both positive factors after u are nondecreasing in q because u≥d and u≥1, respectively. Consequently H(q)≥H(u)=(u+1)(1+u/(2u−1))/(d+1)≥3(dp+c)/(2(d+1)), as u≥v−1. The ratio δ_(p+1)^+/δ_p^+ is at most (p+1)q/[p(q−p)]≤8/3 by p≥1, q≥dp and d≥4. The tilted mean is at most p+8c/(3d+5c), including endpoints c=0,d. The inequality

p+8c/(3d+5c) ≤ 3(dp+c)/(2(d+1))

follows by clearing denominators. The numerator on the right minus left is nondecreasing in p, with coefficient (d−2)(3d+5c). At p=1 it equals

15c²−34c+24 + (d−4)(3d+6−2c) >0.

The quadratic has positive leading coefficient and discriminant −284, and the last factor is positive since c≤d. This proves restoration in each of the four combinations separately, without smoothing actual host capacities or assuming the original conclusion at the failing target.

The preceding carry calculation also works at d=4 in the full local induction. The available bound is K_C≥(d−1)2^(d−2) Z W_A/d≥3 Z W_A, and (d+1)A≤(d+1)Z/d!≤2Z, coefficientwise. Thus K_C−[Z+(d+1)A]W_A≥0. Together with restoration this gives the same K_Y≥B_−B_++A W_A as in mixed-local.md. The noncarry proof of cofinite-arities.md uses only d≥4. Its star and width-one seeds also hold there. Thus at a least failing target in any arity d≥4 the lower mixed K and W_G local invariants hold at all hosts. This is a conditional local result; the outer partition transfer is a separate obligation.

Original paper pages 4–5 define the balanced recursive E and distinguish finite Conjecture 1.1 from limiting Theorem 1.2. SHA-256 of sources/paper.pdf equals 1cbd28547cc0badf10cc900c104ed21617adab9bd34c59fa9ad1935a16ac4268. The 25 project unit tests pass in the recovered repository (c0474ad7474622a7a6a19d94fb87acec640cbd76).
