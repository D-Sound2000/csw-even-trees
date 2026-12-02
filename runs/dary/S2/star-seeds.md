# All star seeds propagate to every multiplicative depth

**Proposed all-host partial theorem.** For every d≥2, 1≤p≤d, h≥0 and n≥p d^h, E_n attains the largest number of leaf-induced copies of E_(p d^h) among all n-leaf bounded-degree d-ary hosts. The maximizer may be nonunique. This extends the perfect-tree and seed-2 families. The binary case is the prior CSW result; hence fix d≥3. The star theorem for p≤d is established in C/star-proof.md, and the pure-target lift and its scalar curvature invariants are in S2/perfect.md. The coordinator separately checked the seed p=2 in coordinator/seed-two.md. The following derivation of all remaining seeds and the small-p capacity estimate is AI work by S2. The user chose the research target and the root-partition direction.

For 3≤p≤d, put f=F_p and let U,W,K,M be as in S2/perfect.md. We establish for all m≥1 the three inequalities K_p(m)≥0, M_p(m)K_p(m)≥W_(dp)(m−1), and f(m)^(d−2) K_p(m)≥2W_(dp)(m−1). The latter follows from the first two by the same within-root multiplicity argument showing f(m)^(d−2)≥2M_p(m). We prove the first two simultaneously by strong induction on m, using the just-stated third bound at smaller hosts.

Write m=dq+r, 0≤r<d. The star crossing is C=e_p(v_1,…,v_d) on balanced child sizes v_i=q or q+1. In the noncarry case 1≤r<d its three successive within terms are L−B,L,L+B where A=f(q), B=f(q+1)−f(q), L=dA+rB. Its crossing values are C_−,C,C_+ with C²≥C_−C_+. One proof of the latter is the changing-child Newton determinant: with e_i the elementary symmetric coefficients on the other d−2 sibling weights, crossing on two distinguished linear inputs is e_p+e_(p−1)(x+y)+e_(p−2)xy. The determinant comparison is e_(p−1)^2−e_p e_(p−2)≥0 by Newton's inequalities. It applies when q=0 as well.

If q≤p−2 then A=B=0 and only the nonnegative crossing determinant contributes. Otherwise q≥p−1≥2, all relevant factors are positive and write R=C_+/C≥1. Conditioning on the size-p subset of child slots with probability proportional to their product, a particular minimum-weight child has inclusion probability ≤p/d. Indeed swapping any other child with that minimum only reduces the weight of the selection that contains exactly the larger one; therefore each other marginal is at least the minimum's, and their sum is p. Increasing the minimum capacity from q to q+1 gives R≤1+p/(dq). Hence (R−1)/(R+1)≤p/(2dq+p).

At q=p−1, A=0 and B=1, so B/L=1/r≥p/(2dq+p). At q≥p, clone one leaf and apply the known all-host extremality at p to obtain B/A≥p/q, hence B/L≥p/(dq+rp)≥p/(2dq+p) since dq≥(r−1)p. The mixed correction in K_p is L(2C−C_−−C_+)+B(C_+−C_−). Since C_−≤C/R and L≥B≥0, it is at least C[(R−1/R)B−(R+1/R−2)L]≥0. Thus K_p(m)≥B²; the exact second difference at target dp is M_p(m)B², as in perfect.md.

At a carry m=dq, q≥1. The crossing central value and its two adjacent increments are C=binom(d,p)q^p and b=binom(d−1,p−1)q^(p−1), because one input leaf count varies linearly on either side. Put A=f(q), B_−=f(q)−f(q−1), B_+=f(q+1)−f(q), W=B_+−B_−. The central determinant equals

K_p(m)=B_−B_+ + b(B_−+B_+) + b² − (dA+C)W.

One has W_p(q−1)≤binom(d−2,p−2)ceil(q/d)^(p−2). At a noncarry q it is exactly e_(p−2) on the d−2 fixed child capacities, while the within change cancels. At a carry q=dv the crossing second difference is zero because only one scalar input varies, and W_p(q−1)=W_p(v−1); iterate, using monotonicity of the upper bound. For q≥2, ceil(q/d)≤q/2 at d≥3 (direct for q=2,3 and the elementary ceiling bound thereafter). Therefore

b²/C=[p(d−1)/(d(p−1))] binom(d−2,p−2) q^(p−2) ≥2W.

Here p≤d ensures the prefactor is ≥1 and p≥3 supplies the factor two. Also A≤q^p/p!, hence (d+1)A≤C since (d)_p≥d+1. For q=1, W=F_p(2)=0. Consequently in every case b²≥[C+(d+1)A]W and K_p(m)≥B_−B_++A W≥0. Multiplication by M_p(m)=A^(d−2), followed by the smaller-host bound A^(d−2)K_p(q)≥2W_(dp)(q−1) and K_p(q)≤B_−B_+, yields
M_p(m)K_p(m)≥W_(dp)(q−1)+A^(d−1)W=W_(dp)(m−1).
No division by A is used at the support boundary. This completes the seed proof.

It remains to justify the first homogeneous lift when p<d. The d=3 argument in perfect.md already applies to p≥2. At d≥4,p≥2, in its remaining comparable range x≥dp and s>x−p−x/[(d−1)p]. For all such x,

x−p−x/[(d−1)p] ≥ 2x/d+1−2/d ≥ 2ceil(x/d)−1.

For the first inequality the difference of the slopes is positive at d≥4,p≥2. At x=dp the required (d−3)p−d/(d−1)≥1−2/d holds at d=4,p=2 (2/3≥1/2); for d≥5 its left-hand side is at least 4−5/4 and the right is less than one. The second bound uses ceil(x/d)≤x/d+1−1/d. It follows that s≥2ceil(x/d). This is precisely the capacity estimate needed to pay the within-child loss in the d≥4 part of perfect.md, so no lower bound p≥d is needed. That argument also covers degenerate padded branches, compares alternative partitions or balances them until termination, and inducts within the full bounded-degree host class.

Starting from each extremal p≤d with its verified curvature, obtain P(dp), inherit the curvature at dp, and repeat. Width p=1 uses the perfect-power proof and p=2 its seed-two extension. This proves the stated family subject to review of the cited prior arguments; it gives no inference for other target widths.
