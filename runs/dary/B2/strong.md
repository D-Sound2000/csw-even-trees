# Strong coefficientwise log-concavity of the hierarchical allocation numbers

**Statement.** For fixed d≥2 let B_0(n)=1, B_1(n)=n (all n≥0). For j≥2 set p=floor(j/d), r=j mod d. If x_i are the balanced d capacities of sum n, zeros included, set
B_j(n)=[z^r] ∏_i (B_p(x_i)+z B_{p+1}(x_i)).
For p=0 interpret B_1 directly, so the recurrence is well-founded; when d=2,j=2,r=0 the B_2 term is immaterial. This table counts subsets whose selected capacities split evenly at each ambient branching until each selection contains at most one leaf. This statement concerns this table only; connection to arbitrary induced copies requires additional arguments.

Write V_j(n)=B_j(n)+tB_{j+1}(n). For every j≥0, a≥b+2≥2,
V_j(a−1)V_j(b+1)−V_j(a)V_j(b) is coefficientwise nonnegative.
In addition (B_j(n), B_{j+1}(n)) has nondecreasing ratio in n in the cross-multiplied sense.

**Zero conventions and support.** B_j(n)>0 precisely when j≤n. A valid subset size cannot exceed n. When n≥j, match the sorted balanced occupied target-capacity list to the sorted host capacities: each target capacity is at most the corresponding available capacity. Induct within the branches. B_0=1 includes n=0. Polynomial sequence coefficients are extended by zeros at both ends.

**A coefficient comparison.** Given nonnegative pairs (f(x),g(x)) with f(x)g(y)≥g(x)f(y) when x≤y, put C_i(h)=[z^i]∏(f(h_l)+z g(h_l)). For componentwise h≥l, all
C_i(h) C_j(l)−C_j(h) C_i(l)≥0 for i≥j.
To see this first take all factor entries positive. When increasing one capacity the difference factorizes as the corresponding pair determinant times D_{i−1}D_j−D_i D_{j−1}, where D are the coefficients of the other factors. These coefficients are log-concave by Newton's inequality (all roots real and ≤0), with interval support, so this factor is nonnegative. Increasing one sibling at a time makes the ratio C_i/C_j nondecreasing. To handle zeros, if any factor pair is zero in either final array its product polynomial vanishes and the claim is immediate. Otherwise smooth each endpoint pair (f,g) to (f+εg,g+εf) for 0<ε<1; this preserves each pair determinant's sign, and the entries are positive. Change each coordinate directly from its smoothed lower endpoint to its smoothed upper endpoint, and let ε tend to zero. Out-of-range coefficients are zero.

**TP2 for the hierarchy.** Induct on j for the ratio ordering of B_{j+1}/B_j. The base j=0 is immediate. If j=dp+r, the two counts for each host are consecutive coefficients r and r+1 of the product with factor entries f=B_p, g=B_{p+1}; this includes r=d−1 since [z^d] is the product of the g's, the next level's zero-residue formula. The identity also holds at j=1 and at n=0,1 by the conventions. Increasing host size increases the balanced child capacity vector coordinatewise when sorted. The coefficient comparison using the induction at p<j proves the desired pair determinant for any two host sizes.

**Strong log-concavity.** Induct on j. At j=0 the polynomial difference is t² (a−b−1). Suppose j=dp+r≥1. For any m let v=floor(m/d), let S(m) consist of d−1 sibling capacities with m mod d entries v+1 and the rest v. Passing from m to m+1 changes one child v to v+1 and keeps S(m) fixed. The sorted vector S(m) is coordinatewise nondecreasing in m, including across the carry. Write
α_S=C_r(S)+t C_{r+1}(S), β_S=C_{r−1}(S)+t C_r(S).
Then V_j(m)=f(v)α_S+g(v)β_S and V_j(m+1)=f(v+1)α_S+g(v+1)β_S, interpreting [z^d] as above.

Take u=floor((a−1)/d), v=floor(b/d), H=S(a−1), L=S(b), so u≥v and H≥L. Put f_0=f, f_1=g, and D_ik=f_i(u)f_k(v+1)−f_i(u+1)f_k(v). The induction for V_p at (u+1,v) gives D_00,D_11,D_01+D_10≥0; if u=v they are zero. Also D_01≥0. When g(v)=0 the latter is immediate; otherwise f(v),f(u)>0 by support and the TP2 ratio order and scalar log-concavity of f imply
g(v+1)/g(v)≥f(v+1)/f(v)≥f(u+1)/f(u).

Expanding the claimed difference, its matching-index terms are α_H α_L D_00 and β_H β_L D_11. The two remaining terms combine to
β_H α_L (D_01+D_10)+(α_H β_L−β_H α_L)D_01.
The coefficients of the last polynomial in parentheses are exactly the ordered coefficient minors of H versus L at index pairs (r,r−1), (r+1,r−1), (r+1,r). All are nonnegative by the coefficient comparison. This proves the induction.

**Generic inference that fails.** An arbitrary family of positive linear polynomials with adjacent coefficientwise log-concavity and increasing coefficient ratios need not have strong coefficientwise log-concavity. For V_0 through V_3 taken consecutively as 100+100t, 100+200t, 100+300t and 99+402t, both adjacent tests pass but the coefficient of t in V_1 V_2−V_0 V_3 is −100. The proof above relies on the recursive structure of the B table.

**Credit.** The coordinator defined the hierarchical proxy and found the adjacent comparison with the changing-child expansion. Worker B derived the strong comparison using the ordered sibling coefficient minors and mixed-state determinant decomposition. The user selected and directed the higher-arity investigation. This theorem alone gives no assertion that the proxy and original counts agree everywhere.
