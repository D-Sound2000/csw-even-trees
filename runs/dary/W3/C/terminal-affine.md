# Affine envelopes remove the rounding in the terminal comparison

At a least failing target let d≥8, k=dp+b with p≥32. On the far/dense complement x>ceil(d(p+1)/2), x<(p+1)(s+p)/(p−1/(d−1))=:R(s+p), the usual transfer is nondecreasing for every root residue. In particular, no such target can be a least failure. This section is a candidate argument independent of per-arity grid enumeration. It uses the established conditional adjacent-ratio monotonicity under the prefix of smaller finite optimalities. The same prefix supplies the local mixed curvature inequalities by carry.md and the archived noncarry/seed proof.

## One weighted slot estimate

For d positive masses z_i, let c slots be marked with probability proportional to the product of their masses. With lambda=(d−c)/(c+1), e_(c+1)(z)/(lambda e_c(z)) is the expected mean *mass* of the unmarked slots by counting each augmentation c+1 times. The ratio is nondecreasing in each z_i by the elementary symmetric Newton inequality on the other d−1 masses. For balanced slot capacities q,q+1 and masses nondecreasing with capacity, the expected mean capacity of an unmarked slot is at most n/d, because swapping a high and low slot proves that the high slot has at least the low one's chance to be marked. These conclusions also hold by continuity whenever e_c>0.

For masses q−H or q+1−H with q−H≥1, if r capacities are high and 0<r<d, the high/low inclusion probabilities satisfy
π_H−π_L=Pr(low marked, high unmarked)/(q−H)≤min(c,d−c)/[d(q−H)].
Indeed π_L≤c/d and 1−π_H≤(d−c)/d. If U is the expected mean capacity of an unmarked slot, n−dU=r(d−r)(π_H−π_L)/(d−c), at c≤d−1. This is at most c/[2(q−H)]: use r(d−r)≤d²/4, and at c≤d/2 use d/(d−c)≤2, while at c≥d/2 use d≤2c. Hence dU≥n−c/2. At r=0 or c=0 this remains immediate. Combining coordinatewise monotonicity with this bound proves the lift:
if a_i(t−H)/L≤w_i(t)≤a_i V(t−B) at the two child values t=q,q+1, with q−H≥1, then for the pure crossing quotient of widths j=di+c and j+1,
a_j(n−dH−c/2)/L ≤ C_(j+1)(n)/C_j(n) ≤ a_j V(n−d B),  where a_j=lambda a_i/d.
Indeed evaluate the monotone quotient at the lower and upper affine masses, respectively. For the upper choose expectation under those affine masses and use the capacity-mean upper bound. The quotient is homogeneous of degree one. The same derivation works at c=d−1 by taking the top elementary coefficient for j+1.

For the bottom star pair J,J+1 with 2≤J≤d−1 take a_J=(d−J)/(d(J+1)). At m≥d, set q=floor(m/d)≥1 and mark J slots with masses q,q+1. The preceding estimate gives pure ratio in [a_J(m−J/2),a_J m]. At J≤m≤d the true ratio is (m−J)/(J+1), which is ≤a_J m, and is ≥a_J(m−J/2) whenever m≥(d+J)/2. For J=1 the true ratio is (m−1)/2 at every m.

At any star width l≥3, m≥d, with (d)_l the falling factorial, the ratio η_l of the contained to crossing term satisfies η_l≤d/(d)_l. Indeed each branch has at most binom(q+1,l)≤q^l/l! subsets, since (q+1)(q−1)≤q²; the crossing is ≥binom(d,l)q^l. For l=2 use η_2≤1/(d−1), as is seen by comparing within and crossing pairs using dΣ a_i²−m²=r(d−r)≤(d−1)m. When m≤d all contained contributions vanish. Thus V_J L_J≤(8/7)(43/42) for J≥2, with V_J=1+sup η_(J+1) and L_J=1+sup η_J. For J=1 set V=L=1 and a_1=1/2.

## Intervening nonstar levels and positivity

Choose P=d^h with J=floor(p/P)∈[1,d−1]. At every level j reached by successive floors from p, and every descending capacity N obtained by floors or ceilings of s or x, one has N≥3j: indeed s>(d/2−1)p−d/[2(d−1)]≥3p−4/7, hence s≥3p by integrality, and x≥s. This implies q=floor(N/d)≥3 floor(j/d) whenever a lift with j≥d is applied; all q−H≥1 below.

At the terminal level, if 2≤J≤d−1 and m<d, we also require m≥(d+J)/2. Write D=d/2−1. From s>D p−d/[2(d−1)] we have floor(s/P)≥floor(DJ−d/[2(d−1)P]). For J≥2 and d≥8, DJ−d/[2(d−1)P]≥(d+J)/2 except that d=8,J=2 gives 6−4/(7P)>5 as desired. More explicitly DJ−(d+J)/2=[(d−3)J−d]/2≥(d−6)/2≥1, so the floor is at least ceil((d+J)/2) whenever (d+J)/2 is integral or the gap is ≥3/2. If d+J is odd, ((d−3)J−d)/2≥3/2 (the only minimum 1 occurs at d=8,J=2); subtracting d/[2(d−1)]<1 leaves the necessary extra half-unit. This applies also when P=1.

Converting each crossing quotient to the full one multiplies lower loss L by ≤1+ε_j and upper loss V by ≤1+ε_j, with ε_j=16d/max(d!,d^(j−d)−d) valid for the pair j,j+1 by S2/tp-all.md. The strictly decreasing positive width chain in reverse is i1≥d and i_{t+1}≥d i_t. At most one i is below d². For its ε≤16d/d!≤1/315 at d≥8. For all subsequent (overcounting all integer i≥d²) ε≤32d·d^(d−i), with sum ≤(32d/(1−1/d))d^(d−d²)<1/10^9, uniformly d≥8. The total multiplicative loss from the full levels, for both endpoints together, is at most exp(2/315+2·10⁻⁹)<1.007, by exp(t)≤1/(1−t). Finally V_p L_p≤1.007(8/7)(43/42)<1.18.

If J≥2, the lower affine offset starts at H=J/2 and lifts to exactly p/2. The upper offset B=0 stays zero. If J=1 both initial offsets equal 1, so at the top B=P, H=(p+P)/2. At every intermediary H≤i, as required. The resulting upper spread is at most
V_p L_p · (x−P)/(s−(p+P)/2) ≤V_p L_p·x/(s−p/2)
for J=1 whenever x+p≤2s, by cross-multiplication. For J≥2 the right bound holds directly. Here x/s<(4/3)R<1.382 at p≥32 because R≤(33)/(32−1/7)=231/223, so x+p≤2s.

## Paying the within loss

We have w_p(x)/w_p(s) < 1.18 (8/5)(231/223)<1.956 since (s+p)/(s−p/2)≤8/5 at s≥3p. For each t=s,…,x−2 and each frozen local sibling a≤ceil((t+2)/d),
2s−t−a ≥2s−(1+1/d)x+1≥0.44s.
For instance a≤x/d+1 and t≤x−2. Thus the scalar telescope amplification in S2/terminal-compact.md/cofinite-arities.md is ≥2^(0.44p)> 4/(2−1.956) at p≥32, using (1+z)^(1/z)≥2 for 0<z≤1. This proves all four coefficients of the three-slot comparisons by the cofinite proof. Every remaining actual root factor dominates its paired local sibling term because s≥a. Multiplying by these nonnegative factors and summing pays the true contained increment in every residue. Root replacement and strictly descending squared sizes are as in cofinite-arities.md. This establishes the claimed exclusion of d≥8,p≥32. A separate reduction or verification handles smaller p if claiming a full arity.

The derivation and tests in this directory are the computational worker's contribution. Original source and previously established reductions are identified in carry.md and the references above.
