# A polynomial bound on the first possible ternary counterexample

Coordinator's second-window derivation, prompted by Dhruv Soundarapandian's direction to seek a target-size mechanism. This uses S2's local polynomial curvature propagation and corrected adjacent-size total positivity, the coordinator's mixed seed certificates and the far-partition absorption lemma. State P(j) for all allowed ternary hosts, all n≥j. If k=3p+b, p≥20 and b=1 or 2, and P(j) holds for all j<k, any failure of P(k) has a witness with even root children and
$$
 n < 3(p+1)(32p\lceil\sqrt p\rceil+p)/(p-1/2).
$$
Consequently for a least failing target ≥60, a host of size O(k^{3/2}) suffices, uniformly across all ternary target digits. This is a witness bound, not an assertion that the bounded comparisons pass. The residue b=0 is excluded at the first failure by mixed-seed/theorem.md.

## A signed contribution at each center

Write F_i for even-on-even counts. At a sorted split s≤m≤x, x≥s+2, the within-child cost of the inward transfer equals the sum over t=s,...,x−2 of W_k(t)=F_k(t+2)−2F_k(t+1)+F_k(t). For b=1 set h=F_p and g=F_(p+1). For b=2 reverse these assignments. The crossing part is then in both cases the coefficient of z in H(s)H(m)H(x), where H=h+zg. The identities below concern the comparable region with all arguments in positive support.

Set r_u=g(u)/h(u), zeta=floor((t+2)/3), K_h=h(t+1)^2−h(t)h(t+2), and K_mix=2h(t+1)g(t+1)−h(t)g(t+2)−g(t)h(t+2). The scalar ratio telescope, as an identity over rational functions in z, gives the exact crossing gain as the z coefficient of the sum
$$
 H(m)H(s)H(x-1)\sum_{t=s}^{x-2}{H(t+1)^2-H(t)H(t+2)\over H(t)H(t+1)} .
$$
To verify, the summand after division is H(t+1)/H(t)−H(t+2)/H(t+1); only the endpoints survive. The t-th coefficient is
$$
 A_t [K_{mix}+B_t K_h],\quad
 A_t={h(m)h(s)h(x-1)\over h(t)h(t+1)},\quad B_t=r_m+r_s+r_{x-1}-r_t-r_{t+1}.
$$
By mixed-seed/theorem.md, under the induction hypotheses both K entries are nonnegative and
$$
 h(\zeta)K_{mix}+g(\zeta)K_h\ge W_k(t).
$$
Indeed this is the first or next-to-last coefficient of the lower local polynomial times its determinant. Reversing the two width columns reverses polynomial coefficients. The child widths and all their required ancestors are strictly less than k. Thus A_t≥h(zeta) and A_t B_t≥g(zeta) suffice. No same-column extremality or guessed monotone transfer is assumed.

## Growth and the explicit small region

Let s≥32p ceil(sqrt(p)). The far-partition lemma handles x≥(p+1)(s+p)/(p−1/2) via transfer or direct absorption. In the complementary region x−s≤2s/p+2p (expand the fraction, p≥20). Consequently x/s≤1+2/p+2p/s<1.12. In particular s/4≤zeta≤s/2 and 2 zeta≤s, using t≥s≥32p sqrt(p), t≤x−2. All capacities in the ratio estimates exceed p+1.

Put w_u=F_(p+1)(u)/F_p(u). By S2/tp-all.md with its correction w is nondecreasing under the lower P hypotheses. Upper deletion at p+1 and lower cloning at p give
$$
 w_{u+1}/w_u\le u(u+1)/(u^2-p^2)=1+(u+p^2)/(u^2-p^2).
$$
For u≥zeta≥s/4≥2p this yields log(w_(u+1)/w_u)≤2/u+2p²/u². For u≥s we can sharpen 2/u to 1.01/u, using s≥32p sqrt(p) and 1/(1−p²/s²)<1.01. Therefore
$$
 \log(w_x/w_s)\le(2s/p+2p)(1.01/s+2p^2/s^2)
 \le 2.02/p+6.02p/s+4p^3/s^2 < 1/6.
$$
The last strict inequality already holds at p=20 using sqrt(20)>4 and s≥32p sqrt(p). Hence w_x/w_s <6/5 (exp(1/6)≤1/(1−1/6)). In the larger ratio, the exact product of (u+1)/u is preferable: w_(u+1)/w_u ≤(1+1/u)/(1−p²/u²), so
$$
 w_s/w_{\zeta}\le(s/\zeta)\exp(2p^2\sum_{u=\zeta}^{s-1}1/u^2)
 \le 4\exp(16p^2/s).
$$
Here for zeta≥2, sum_{u≥zeta}1/u² ≤1/(zeta−1)≤2/zeta≤8/s. The log bound −log(1−v)≤2v applies at v≤1/4. Let R=4 exp(16p²/s)≥1.

If r=w, monotonicity gives B_t≥2r_s−r_t≥(4/5)r_s ≥r_zeta/2. If r=1/w then B_t≥2r_x−r_s≥(2/3)r_s≥r_zeta/(2R). Thus always B_t≥r_zeta/(2R). It remains to pay this factor with capacities.

Writing j=p or p+1 for the width of h, P(j) and the binary cherry blow-up of every leaf at a zeta-host yield h(s)≥2^j h(zeta) when 2 zeta≤s (extra leaves can be attached preserving all lifted copies). Monotonicity gives A_t≥h(s)^2/h(t). The one-step deletion bound gives log(h(u+1)/h(u))≤2j/s for u≥s because j/(u+1)≤1/2. It follows that
$$
 h(t)/h(s)\le\exp(4.2+4.2p^2/s).
$$
In fact j≤1.05p. Combining with R, it suffices to have 2^p≥8 exp(4.2+20.2p²/s). Since s≥32p sqrt(p), its logarithm follows from (p−3)log 2 ≥ (p−3)/2 ≥ 4.2+(20.2/32)sqrt(p) for p≥20. At 20 use sqrt(20)<5, and the left side subsequently grows faster (or use sqrt(p)≤p/4 for p≥20). Therefore A_t≥2R h(zeta), proving both inequalities at every t. This settles all the large-s comparable transfers.

## Turning the estimate into a witness

For the least failing n at width k, replace lower children by even trees using smaller-target optimality and same-target induction at smaller hosts. Among its violating even-child root vectors take one minimizing the sum of squared capacities. Every inward transfer strictly lowers this integer, so a weakly improving transfer contradicts this choice; direct absorption contradicts violation. Zero or undersized parts cannot violate by superadditivity. A balanced vector has score F_k(n). The far region is excluded, as is the large-s comparable region just treated. Thus s<32p ceil(sqrt(p)) and n≤3x below the claimed bound. For finitely many p<20 the previously established computable finite cutoff applies. No human or external review is implied.
