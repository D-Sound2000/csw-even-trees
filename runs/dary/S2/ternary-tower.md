# Two mixed ternary residues above every perfect power

**Candidate theorem.** For every h≥1, each of the widths 3^h+1 and 3^h+2 has the full finite extremality property among all ternary hosts, uniformly in host leaf count. The top target child sizes are genuinely unequal. The source statement and reduction are those in B/reduction.md. The proof needs the local coefficientwise determinants at X_9 and their inherited versions spelled out below. This is a candidate pending verification of that local seed and independent review. The structural AI worker derived this lifting and its finite seed computations; the coordinator supplied the exact mixed telescope, the local seed investigation, far-root absorption, and the previously proved marked-cell bands. The user chose and authorized this research target and specifically asked for uniform higher-arity reductions.

Use f_p(n)=F_p(n), g_p(n)=F_(p+1)(n), X_p=f_p+z g_p. For ternary p=3^r, p≥3, write f,g,w=g/f when p is fixed. The complete p target is extremal at all hosts and f is scalar log-concave by perfect.md. Suppose P(p+1) and the local invariant

K_X(m)=X_p(m)^2−X_p(m−1)X_p(m+1)≥0,       X_p(a)K_X(m)≥W_G(m−1)

hold, where m≥1, a=floor((m+1)/3), G=Σ_(b=0)^3 z^b F_(3p+b), W is the forward second difference, and inequalities are coefficientwise. Thus K_f,K_mixed,K_g≥0, and at t=m−1 the b=1,2 within costs are bounded respectively by f(a)K_mixed+g(a)K_f and g(a)K_mixed+f(a)K_g. The TP2 order of w is also needed. It follows from tp-all.md with its Newton correction applied along the chain j=p,p/3,…: the only genuine optimality hypotheses at the recursive step are P(j),P(j+1) and those at its lower pair; the finitely certified base needs none. Therefore all relevant P at smaller powers and one above them in the present induction suffice. E3 independently derived this ratio order for the special power pairs.

## An incidence deficit bound for all perfect powers

For n≥p define D_p(n)=(n−p)f_p(n)−2g_p(n), and set D_p(n)=0 for n<p. Each E_(p+1) has exactly two deletions yielding E_p, by following the unique exceptional branch to the bottom cherry. Thus D_p counts failed one-leaf extensions and is nonnegative and at most (n−p)f_p(n) when n≥p. At p=1 it is zero. At p=3l and an even root with capacities a_1,a_2,a_3, its exact recurrence is

D_p(n)=Σ_i [D_p(a_i)+(n−a_i) f_p(a_i)] + Σ_i D_l(a_i) Π_(j≠i) f_l(a_j).

It follows by expanding the ordinary recurrences for both widths, using n−p=Σ(a_i−l); the formula for a_i<l still holds since f_l and g_l both vanish.

For p≤n≤2p the parent targets force one selected leaf per each of p terminal positions at depth log_3 p; all terminal capacities are one or two. At every earlier fork its largest child has capacity at most twice its target child width, smaller than the target parent width. Thus f_p(n)=2^(n−p), and every unused leaf can extend a successful set to E_(p+1). Hence g_p(n)=(n−p)f_p(n)/2. We claim for all n≥2p

0≤D_p(n)≤ (n−2p) f_p(n)/3.

Here are detailed constants. At p=3 and n=7,8, the contained fraction η=Σ f_3(a_i)/f_3(n) is 1/13 and 2/20 respectively, from the explicit counts 13 and 20. Since the child deficit D_1 vanishes, D_3≤(n−3)η f_3. This yields D_3/[(n−6)f_3]≤4/13 in these two cases. At n≥9 write n=3q+r so q≥3. The crossing C=q^(3−r)(q+1)^r is positive; f_3(a)≤a³/24 by the extremal star density bound. For r=0,1,2 respectively, L/C with L=Σf_3(a_i) is at most (1/24) times 3, 2+(4/3)^2, or 1+2(4/3), all ≤4/24. Thus η≤1/7 and (n−3)/(n−6)≤2, giving the same 4/13 bound.

At p≥9, children have a_i≥2l when n≥2p. The crossing deficit, divided by f_p(n), is at most c_l (n−2p) if the preceding deficit constant is c_l; contained terms are at most (n−p)η f_p(n). When any contained term exists n≥3p−2, so (n−p)/(n−2p)≤16/7. To bound η, first note f_3(t)≥13 f_3(ceil(t/3)). Up to t=14 the nontrivial values are f_3(7…14)=13,20,30,40,53,70,88,110 from the star recurrence (at t≤6 the right side vanishes). The needed inequality is simply f_3(t)≥13 times the corresponding f_3(3),f_3(4),f_3(5)=1,2,4, as verified by these exact recurrence evaluations. For t≥15, u=floor(t/3)≥5 gives f_3(t)/f_3(ceil(t/3))≥24(u/(u+1))³≥13 from the crossing lower bound u³ and the same density upper bound. (When the denominator vanishes the comparison is automatic.)

For p=9 put H_p=13³−3; for p≥27 put H_p=3^(p−3)−3. In all cases f_p(t)≤f_l(t)^3/H_p. Indeed f_l(t) dominates its value at any balanced child by at least 13 at l=3, or by 3^(l−1) in general from clone expansion of the smaller host (perfect target extremality; see tp-all.md). Apply the balanced recurrence and host induction to bound its contained and crossing parts, a geometric-series estimate. At n≥3p−2 the root quotient q≥p−1 and deletion gives f_l(q+1)/f_l(q)≤(q+1)/(q+1−l)≤3/2. Hence η≤3(3/2)^3/H_p=81/(8H_p). The deficit constants can therefore accumulate at most (16/7)81/(8H_p) at each step. Starting at 4/13, the p=9 increment is less than 11/1000; the sum over all p≥27, even allowing every integer p, is less than 1/1000 by the geometric bound 1/(3^(p−3)−3)≤2·3^(3−p). These total less than 1/3. This proves the stated defect estimate, hence, on n≥2p,

(2n−p)/6 ≤ w(n) ≤ (n−p)/2.

## Root transfer at large capacities

Consider either k=3p+1 or 3p+2 at a root with even children of sizes s≤m≤x; replacements in an arbitrary host require only P(p),P(p+1) and host induction at k. If s<p the crossing vanishes. If x≥R(s+p), R=(p+1)/(p−1/2), the coordinator's far-root alternative gives either direct domination or a nondecreasing transfer. Suppose henceforth s≥p and x<R(s+p), x≥s+2.

Let y=x−1 and w_i=w(i). The deficit bounds give
w_y/w_s ≤ [R+(R−1)p/s]/[2/3−p/(3s)] on s≥2p.
Write a=floor((t+2)/3) for t=s,…,x−2, and L=2s−t−a. Since t+2≤x, L≥2s−4x/3. If L≥0 then a≤s. Scalar log concavity and monotonicity give
f_s²/f_t ≥ f_a(1+p/s)^L.
In fact moving t−s units from t to a yields f_t f_a≤f_s f_(s−L); cloning gives f_s/f_(s−L)≥(1+p/s)^L if the lower value is positive. If it vanishes then f_a vanishes too by the first inequality and f_t>0.

In each of these three regimes choose the indicated ratio bound ρ<2 and amplification A:

* p≥81, s≥8p/3: R≤164/161, p/s≤3/8 yield w_y/w_s≤63/32 and L≥s/8. Thus A=(1+p/s)^L≥2^(p/8)≥1024 using (1+z)^(1/z)≥2 for 0<z≤1. In particular A≥4/(2−ρ).
* p=27, s≥4p: R=56/53, p/s≤1/4 give ρ=15/8 and L≥s/5, hence A≥2^(p/5)≥32=4/(2−ρ).
* p=9, s≥32p: R=20/17, p/s≤1/32 give ρ=11/6 and L≥3s/8. As (1+z)^(1/z) decreases, A≥(33/32)^108>24=4/(2−ρ); the last is a fixed integer comparison 33^108>24·32^108.

At this point all f,g values from s upwards are positive. Denote the pure inward gain on two moving factors by D_f=f_(x−1)f_(s+1)−f_x f_s and the mixed gain by D_m=g_(x−1)f_(s+1)+f_(x−1)g_(s+1)−f_x g_s−g_x f_s. For k=3p+1 the full crossing gain is f_m D_m+g_m D_f. By the exact telescope in strip-all.md its t-summand is

f_s f_(x−1) f_m [K_mixed(t+1)+(w_s+w_y+w_m−w_t−w_(t+1))K_f(t+1)]/[f_t f_(t+1)].

The coefficient of K_f is at least 2w_s−w_y≥(2−ρ)w_s. Monotonicity of f gives f_(x−1)≥f_(t+1), and f_s f_m/f_t≥A f_a. Since w_a≤w_s whenever f_a>0, this pays f_a K_mixed+g_a K_f, which dominates W_k(t). If f_a=0 both f_a and g_a vanish and the summand is nonnegative.

For k=3p+2 swap f,g and put v_i=1/w_i. The corresponding t-summand has bracket K_mixed+(v_s+v_y+v_m−v_t−v_(t+1))K_g. The same displayed deficit estimate in fact bounds w_x/w_s≤ρ, since it used x<R(s+p) and w_x≤(x−p)/2. Thus even when m=x, both v_m,v_y are ≥1/(ρ w_s), and v_t,v_(t+1)≤v_s. The bracket lower bound is (2/ρ−1)/w_s times K_g. The prefactor after dropping g_(x−1)/g_(t+1)≥1 is at least (w_s/ρ)A f_a by monotonicity of w, f. Thus it pays g_a K_mixed+f_a K_g since A≥4/(2−ρ)≥ρ²/(2−ρ). This covers W_k(t). Summation pays the entire within loss in both cases.

## The remaining capacities for perfect child sizes

At p≥81 and p≤s<2p, the two profiles on [p,2p] are geometric and geometric times (n−p)/2, as above. If x≤2p, nondecreasing crossing after transfer follows by factoring out the common fixed power of 2: the elementary symmetric polynomial of the three quantities (n_i−p)/2 increases under balancing (for degree one it stays fixed). Within loss vanishes there. If x=2p+1, both larger-end growth ratios across 2p→2p+1 are ≤2. Indeed 2p+1 has one terminal position of size three and every other position size two. For the complete p-copy, all upper forks above the final row are forced, and one extra possibility is a complete bottom star contained in the size-three cell. This gives f(2p+1)=3·2^(p−1)+2^(p−3). For g(2p+1), aligned selections contribute 3·2^(p−1)[(p−1)/2+1]; selecting the exceptional bottom star wholly inside its size-three cell permits the one larger marked pair only outside that row, giving 2^(p−3)(p−3)/2 more. Thus R_f(2p)=13/8 and R_g(2p)=(13p+9)/(8p)≤2. For x≥2p+2 deletion gives every larger-end ratio ≤x/(x−p−1)≤2. On the smaller end f(s+1)=2f(s), g(s+1)≥2g(s), even when g(s)=0. Every individual crossing assignment consequently has nonnegative gain. For x<k the within loss is zero. At x≥k the stronger upper bound x/(x−p−1)≤(3p+1)/(2p) gives relative crossing gain at least 2/[(3p+1)/(2p)]−1≥1/5≥1/(n−x). In that case use the same transfer-or-direct-domination argument as in coordinator/growth.md. Specifically when the score falls, the old crossing is at most (n−x)U_k(x), and increment superadditivity gives original score ≤F_k(n).

At 2p≤s<8p/3, when x≥3p+1, every smaller-end growth ratio is ≥20/13. To see this, at depth log_3(p/3) the terminal capacities at n=s or s+1 are in {6,7} or {7,8}. Every target of p or p+1 leaves crosses every higher fork: at its bottommost such fork the smaller target width is 9 while the single-child capacity is ≤8; at higher forks scale both by the same power of 3. Therefore it selects an E_3 per terminal group, with one E_4 group for the upper width. The f profile increases by 13/8 or 20/13 as one group grows 6→7 or 7→8. The quotient g/f is the sum of the terminal ratios 12/8,24/13,45/20 for the corresponding sizes, which are nondecreasing. Thus g grows at least as fast as f. Every large-end growth ratio is ≤(3p+1)/(2p) by deletion, so the relative gain is at least (p−13)/[13(3p+1)]≥1/(4p)≥1/(n−x) at p≥81; use the same alternative. For s≥2p and x≤3p, w_s≥p/2 by TP2 and w(2p)=p/2, while w_x≤p by incidence. The two telescope brackets are nonnegative by the ratio-at-most-two argument, also for the middle endpoint m=x; there is no within loss since x<k.

For p=9 or 27 below its respective large-capacity threshold, ternary-tower-base.py compares the finite exact recurrence for each s,x,m in the remaining comparable range and both b=1,2. The root domain is p≤s<32p or p≤s<4p respectively, with x from s+2 through floor([2(p+1)(s+p)−1]/[2p−1]) and s≤m≤x. It tests the actual crossing differences plus within change and stores every input and verdict. All 360 guarded inputs completed successfully, covering 540,400 exact score comparisons. No structural proxy enters these finite checks.

## Induction and dependencies

P(4),P(5) and P(10),P(11) are previously established ternary results. Supply the local seed X_9 from the coordinator's local determinant certificate (it may itself use X_3 with its proven target widths). Starting at p=9, the preceding partition argument proves P(28),P(29), then mixed-local.md at j=27, predecessor 9≥6, gives the local invariant X_27 using P(27),P(28),P(9),P(10) and X_9. Next obtain P(82),P(83), then inherit X_81 analogously. At every later p=3^r, first prove P(3p+1),P(3p+2) from P(p+1), X_p, the pure complete-target theorems and the earlier ratio orders; only then inherit X_(3p) from X_p, P(3p),P(3p+1),P(p),P(p+1). No P(3p+2) is needed to continue the next level. At any fixed new target, optimizing arbitrary host children uses only smaller target p,p+1 and the same target at strictly smaller host size. The transfer-or-bound alternatives terminate since improving transfers reduce the squared size sum. This closes the mathematical implication uniformly in h, contingent on the declared local seed and finite comparison results.
