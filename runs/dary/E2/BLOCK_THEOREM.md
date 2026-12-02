# Joint all-host bound for ternary target widths 10, 11 and 12

**Claim.** For k=10,11,12 every rooted tree of maximum outdegree three, with all internal outdegrees two or three and n≥k leaves, has at most F_k(n) induced copies of the even ternary k-leaf tree. Here F_j(t) counts the copies in the even ternary t-leaf tree and F_j(0)=0 for j>0. A copy counts one leaf subset.

**Dependencies and credit.** The owner, Dhruv Soundarapandian, directed the second window to test this block and the transfer versus carry obstruction in a genuinely general induction. Codex worker E2 (“oracle”) derived the following proof and implemented its finite arithmetic after examining the exact ternary root-score counts, the C/C2 transfer proofs, and the coordinator’s leading curvature margin. We use the reviewed smaller-target cases 3,4, the source maximum/limiting density, the cloning and deletion averages, and the coordinator’s far-root absorption lemma in coordinator/growth.md. The block does not need all-host extremality for 7,8 or 9. The power-envelope constants are specialized to the children of widths 10–12. Review of this proof is a separate step.

### Reduction

Let (s,m,x) be the increasing list of root child sizes, padded with zeros. Write k=3p+b for these targets. The crossing polynomial is the sum over the distinct assignments (i,j,h) of child widths (p or p+1, with b large children) of F_i(x)F_j(s)F_h(m). For b=0 all are p. Write H for the number of distinct assignments times the product a_i a_j a_h, where a_3=1/24 and a_4=1/52.

Within-child counts are bounded by F_k at smaller hosts by host induction. Smaller-width optimality bounds all crossing factors. When s<p the crossing vanishes, and superadditivity of F_k controls the root. For a noncentered positive split x≥s+2, the far-root lemma states that if x≥i_max(s+p)/(p−1/2), then a transfer of one leaf from x to s does not decrease total score, or the current score is already bounded by F_k(n). Here i_max=max(i,j,h). Consequently it suffices to prove a nondecreasing transfer in the complementary interval. It obeys x<8(s+3)/5 for k=10,11, and x<8(s+4)/7 for k=12, with s≥3 or s≥4 respectively. Every allowed transfer decreases the integer sum of squared part sizes. Finite descent, with a centered split attaining F_k(n), finishes the root comparison once the complementary transfer claim is proved.

### Integer-argument envelopes

Write U_i(t)=F_i(t+1)−F_i(t) and W_i(t)=U_i(t+1)−U_i(t). For i=3,4 and t≥i,
   
a_i(t)_i ≤ F_i(t) ≤ a_i t^i,  
i a_i (t−i+1)^(i−1) ≤ U_i(t) ≤ i a_i(t+1)^(i−1),

where (t)_i is the falling factorial. The upper bound on F also holds for all t≥0. To see the lower bound, sampling smaller leaf sets in an arbitrary large host shows the finite maximum density at t is at least its limiting value I= i! a_i. The smaller-target theorem identifies the finite maximizer. For the upper bound, replace each leaf of the given t-host by an M-leaf tree. Each old copy lifts M^i ways, so limiting inducibility gives F_i(t)≤a_i t^i after division by (tM)^i. The constants a_i follow from the published asymptotic recurrence (or its specialization to even host sizes): 1/(3³−3) and (3/2)/(3⁴−3). Applying indexed cloning at t and deletion at t+1 gives t U_i(t)≥i F_i(t) and (t+1)U_i(t)≤i F_i(t+1). The latter bound yields the upper U envelope even on zero support.

For all t≥0,
   
W_i(t) ≤ a_i L_i(t+2)^(i−2),   L_3=8, L_4=130/9.

For i=3 this is W_3(t)≤(t+2)/3, also immediate from W_3(3v+r)=v+r for r=0,1 and W_3(3v+2)=W_3(v). For i=4 the off-carry formula is W_4(3v+r)=2v(v+r)+binom(v+r,2) for r=0,1. Indeed the two changed leaf factors in its root generating polynomial L(a)=a+binom(a,2)z have difference 1+vz; extract z from their product with L(v+r). This expression is ≤(5/18)(t+2)^2, because v+r≤(t+2)/3. At the carry W_4(3v+2)=W_4(v)+(v+1)^2, bounded by (5/18)(3v+4)^2 from induction. These are the displayed constants.

### Paying for the change in within-child counts

For k=10–12 the forward second difference at every t satisfies
   
W_k(t) ≤ 32 H ((t+4)/3)^(k−2).                                             (1)

For t=3v+r, r=0,1, obtain the exact second difference by making changes in two distinct root child slots each initially v. Each oriented crossing term becomes U_i(v)U_j(v)F_h(v+r); within contributions cancel. Every i,j≤4, and the envelopes above bound each resulting term by 16 a_i a_j a_h(v+1)^(k−2). At r=2 both changes occur in the same slot, with the others of size v+1. Thus the exact second difference is W_k(v) plus the sum of W_i(v)F_j(v+1)F_h(v+1). The latter sum is ≤16 H(v+2)^(k−2) because L_i≤16. By induction the recursive term is ≤32H((v+4)/3)^(k−2)≤16H(v+2)^(k−2), using (v+4)/(3v+6)≤2/3 and k−2≥8. This proves (1), including the small-host zero cases.

For fixed middle size m, the crossing gain of transferring (s,x)→(s+1,x−1) equals the sum over t=s,…,x−2 and oriented assignments of
   
[U_i(t)U_j(s)−W_i(t)F_j(s)]F_h(m).                                         (2)

This follows by telescoping the old and new products. The constant terms U_j(s)F_i(s)−U_i(s)F_j(s) cancel after summing the exchanged orientations i,j. The within loss equals the sum of W_k(t) over exactly the same interval.

Take S=512 and s≥S. Write u=t/s≥1, l=(1−3/S)^3, e=(1+2/S)^2 and M=(1−3/S)^4. Then U_i(t)≥i a_i t^(i−1)l, W_i(t)≤L_i a_i t^(i−2)e, and F_h(m)≥a_h s^h M. In (2) keep like or symmetrized orientations together *before* applying this last lower bound to the middle count. For an equal pair i=j, the bracket divided by a_i² s^(2i−2) is at least
u^(i−2)(i² l² u−L_i e).
For a mixed pair with i=4,j=3, the sum of the two brackets divided by a_4 a_3 s^5 is at least
u [12 l²(u²+u)−(L_4 u+L_3)e].
The bracket in this last expression increases for u≥1, since 36 l²>L_4 e. Define
c=min(9l²−8e,16l²−L_4 e,(24l²−(L_4+8)e)/2).
This positive number works per orientation after symmetrization, giving total (2) at least c M H s^(k−2) at each t.

Throughout the near region, (t+4)/(3s)≤(8S+44)/(15S)<1: use t≤x−2 and the looser x≤8(s+3)/5 for every k in the block. Exact rational arithmetic gives
c M >32 ((8S+44)/(15S))^8.
The standalone constants.py, with input 512, checks both inequalities and gives cM=5967803161134991921866604184/22282920707136844948184236032. The lower bound on the crossing gain thus covers (1), proving the transfer for large s.

### Finite remainder

For 3≤s≤511 and each s+2≤x<8(s+3)/5, block.py tabulates F_3, F_4, F_10, F_11 and F_12 by their exact balanced root recurrences. It checks that the three crossing changes in the pair (s,x), namely pure-3, pure-4, and the sum of the mixed (3,4) and (4,3) changes, are each nonnegative. All possible middle terms multiplying these changes are F_3(m),F_4(m), nondecreasing in m. Consequently checking the full gain at m=s suffices for all s≤m≤x. The twelve-leaf comparison uses only s≥4 and 7x<8(s+4). The integer endpoints in the fixed jobs cover every required pair. With the earlier within loss restored, the minima of the full transfer gains were respectively 0 at (s,x)=(3,5), 1 at (3,5), and 4 at (4,6). There were 80,117 comparisons for each of k=10 and k=11 and 20,212 for k=12. No failed predicates occurred. This completes the finite remainder and therefore the claimed all-host inequalities.

The mathematical programs block.py and constants.py use the standard pipeline execute.py. Input ranges are in block-jobs.json and constants-jobs.json; each confirmed run's original JSON and exit status are archived separately.
