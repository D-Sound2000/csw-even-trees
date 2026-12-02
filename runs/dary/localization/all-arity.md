# The same polynomial localization works for every arity given the local pair

Fix d≥3, p≥20 and k=dp+b, 1≤b≤d−1. Assume P_d(p), P_d(p+1) (all hosts and sizes). Let X=F_p+z F_(p+1), K_X(t+1)=X(t+1)^2−X(t)X(t+2). Assume coefficientwise nonnegativity of K_X and the local comparison [z^b] M_X(t+1)K_X(t+1)≥W_k(t) for every t≥0; here M is the product of the d−2 unchanged sibling polynomials in the balanced host second difference as in S2/mixed-local.md (in particular every capacity there is ≤ceil((t+2)/d)). Then any failure at k has a witness of size
$$
 n < d(p+1)(32p\lceil\sqrt p\rceil+p)/(p-1/(d-1)).
$$
This is an all-arity conditional reduction. For d=3 the local prerequisites have been proved inductively at a least failure. Their complete uniform derivation at arbitrary d remains open. The paper's host class, even children and count normalization are as in the run's target.

**Proof.** It is enough to treat the non-far region at s=min, x=max, x≥s+2, s≥32p ceil(sqrt(p)); see coordinator/growth.md. Bound x−s≤2s/p+2p, x/s<1.12, since d≥3. The two-sided one-step quotient estimate in elementary-ratios.md implies that the maximum/minimum ratio of w=F_(p+1)/F_p on the whole interval [s,x], in either orientation, is ≤6/5. Its derivation in theorem.md uses only the two cloning/deletion hypotheses. For all t in [s,x−2], every local sibling capacity is at most ceil(x/d)≤s/2 (for example x<1.12s, s≥100). All numerical inequalities below are uniform in d.

Choose the orientation h,g of F_p,F_(p+1) so the less frequent state g occurs l=min(b,d−b) times. Write r=g/h. The three entries of the local determinant K are K_h,K_mix,K_g (pure, mixed, pure). Write M_j=[z^j] product of (h+zg) over the d−2 actual middle capacities and V_j for the same coefficient over the local sibling capacities in the assumed inequality in this orientation. Out-of-range coefficients are zero. The crossing gain from transfer is M_l times the pure h pair gain, M_(l−1) times the mixed pair gain, and M_(l−2) times the pure g pair gain. The middle coefficients stay fixed through the transfer.

For t=s,...,x−2 let a_u=u(s)u(x−1)/(u(t)u(t+1)) for u=h,g and C=r_s+r_(x−1)−r_t−r_(t+1). Apply the scalar telescope to h and g, and differentiate the h+zg pair telescope once at z=0 as in theorem.md. Exactly the following t-summand is obtained:
$$
 a_h [(M_l+C M_{l-1})K_h+M_{l-1}K_{mix}] + a_g M_{l-2}K_g.
$$
Let r0 be the smallest r on [s,x]. Since the ratio spread is ≤6/5, C≥−(2/5)r0. The elementary-symmetric extension inequality gives M_l/M_(l−1)≥ (d−1−l)r0/l: append each unused middle index and count each l-subset l times. Here 1≤l≤floor(d/2)≤d−2 and (d−1−l)/l≥1/2 (the endpoint d=4,l=2 is allowed). Hence M_l+C M_(l−1)≥ M_l/5.

For each actual middle branch paired with one local sibling, F_j(middle)≥2^j F_j(local) for either j=p,p+1 by doubling every leaf in a local even host and appending leaves, using P_d(j); at zero local size both sides of the required weak inequality are immediate. Thus M_e≥2^{p(d−2)}V_e for every e. For u=h,g, a_u≥u(s)/u(t)≥exp(−4.2−4.2p²/s) by the elementary deletion bound already shown in theorem.md. For p≥20, 2^p≥5 exp(4.2+4.2p²/s), by the stronger numerical bound in theorem.md, whose proof only used s≥32p sqrt(p). Consequently every multiplier above is at least the corresponding local multiplier V_l,V_(l−1),V_(l−2). The local determinant entries are all nonnegative. Sum and apply the assumed local comparison to dominate W_k(t) at each center, then telescope over t. At the least failing n select a violating vector of minimum sum of squared sizes as in theorem.md; all large-s transfers and all far vectors are excluded. This proves the cutoff. No unconditional general-d local pair is asserted. Coordinator derivation, second research window.
