# Finite tests for propagation along an infinite column family

Suppose d≥3, i≥2, Conjecture 1.1 holds for each target through i at every host size, and the curvature estimate in cutoffs/shift.md holds at i. These hypotheses are available in the fully verified initial ternary columns. The following terminating test determines whether the homogeneous curvature conditions of S2/perfect.md hold at the seed i. A failure of a test is a failure of that sufficient curvature condition. If the seed passes and i≥d, the source theorem holds at every target i d^a, a≥0, every host size and admissible shape.

Recall f=F_i, U=Δf, W=Δ²f. K(m)=U(m−1)U(m)−f(m)W(m−1). Put L=L_i, A=a_i and
    P(S)=i²(1−i/S)^(2i−2)−L(1+(i−1)/S)^(i−2).
For m≥S>i the lower envelope U_i(m−1)≥i A(m−i)^(i−1), also valid for U_i(m), the upper envelope f(m)≤A m^i, and the shifted W bound give K(m)≥A² m^(2i−2) P(S).

Take S by doubling until P(S) exceeds both
    i²(1/d+1/S)^(2i−2)
and
    d^(2−2i)[ (i²/2)(1+d/S)^(2i−2) + L(1+d(i−1)/S)^(i−2) ].
Termination follows since i²−L≥i² d^(1−i), and d^(i−1)≥3>3/2 with L≤i².
Test all m=1,...,S−1 for K(m)≥0, M_i(m)K(m)≥W_{di}(m−1) and f(m)^(d−2)K(m)≥2W_{di}(m−1) by the balanced recurrence. This is finite with exact entries.

For m≥S, K≥0 by the lower bound. At a noncarry m=dq+r, r>0, it suffices that K(m)≥U_i(q)^2 by the exact formula for W_{di}. The latter is ≤i² A² (q+1)^(2i−2), covered by the first test. At a carry m=dq the induction on m gives W_{di}(q−1)≤f(q)^(d−2)K(q)/2, and K(q)≤U(q−1)U(q)≤i² A²(q+1)^(2i−2). The exact carry formula bounds W_{di}(m−1) by f(q)^(d−2)[K(q)/2+ f(q)W_i(q−1)], with zero support cases requiring no division. The upper envelopes in the latter bracket at q=m/d give precisely the second test after division by A²m^(2i−2). In both cases f(m)^(d−2)≥2M_i(m) at supported cells as in S2/perfect.md, by the within-child portion of the recurrence and the sibling multiplicities. The implication also holds when M=0 since W_{di}=0 in that case and K≥0. This establishes the third bound for the next carry step. Thus there are no untested infinite tail obligations for the seed. For i<d the scalar-to-global multiplication step additionally needs a first multiplication proved separately or a direct comparable-capacity check.

For ternary targets with 1≤i≤12 the only additional primitive seeds beyond the families 3^h and 2·3^h are 4,5,7,8,10,11. The corresponding sufficient thresholds, from radius.py, are 512,1280,7168,16384,40960,45056. Reproduction and final coverage are listed in the evidence summary. The target-size closure relies on the prior column replays and mathematical reviews; it supplies no finite bound on the least significant nonzero base-3 digit position for a general target.
