# All non-far roots with minimum capacity at least 24p

At a least failing target k=dp+b in any of the remaining degrees 4≤d≤11, let p≥3. Assume the adjacent local determinant theorem from W3/C/carry.md, the within-host superadditivity, and the corrected lower-width TP2 theorem. The within contribution and crossing formula are as in B/reduction.md. The vertices with two through d children include padded roots. Below we establish every residue, including 0, for s=min capacities at least 24p. Use x=max, x≥s+2; by absorption we may assume x<R(s+p) with R=(p+1)/(p−1/(d−1)). Write tau=R−1≤3/(2p), so R≤3/2.

## Controlled spread

Let J0=ceil(24/d). If p<d J0 put P=1 and J=p. Otherwise choose the largest power P of d with floor(p/P)≥J0, and put J=floor(p/P). Then P≥d, J0≤J<dJ0. In both cases J≤32 since 4≤d≤11. Write w_i(u)=F_(i+1)(u)/F_i(u). All these ratios are supported at the capacities used below.

For P=1 put e=(x−s)/s≤3/(2p)+3/(2·24). Cloning at p and deletion at p+1 give w_p(u+1)/w_p(u)≤u(u+1)/(u²−p²). Thus log(w_p(x)/w_p(s))≤ e(1+p/24)/(1−1/576). The numerator is at most 1.5/p+3/24+1.5p/576, a convex function whose maximum on [3,32] is at 3 or 32. Both endpoints yield log spread <0.64 after division.

For P>1 let S=floor(s/P)≥24J and X=ceil(x/P). Repeated division as in S2/terminal-compact.md or localization/linear.md bounds the spread by E times the terminal spread w_J(X)/w_J(S). Specifically, if i≥dJ≥24 is an upper width, full positive F_i within/cross ratio is ≤1+epsilon_i, epsilon_i=16d/max(d!,d^(i−d)−d), via S2/tp-all.md; for the adjoining state use the same bound for i or the smaller bound for i+1. A term with zero within count needs no estimate. The adjacent *crossing* ratio is (d−c)/(c+1) times a weighted average of the lower ratios on the nearest two capacities, by counting marked-slot additions, including the upper digit carry c=d−1. TP2 puts this average between the two endpoint ratios, and the digit factors cancel along the ratio of endpoints. Iterated rounding gives precisely S,X. Along either chain the upper-level widths strictly decrease, hence E≤exp(2 sum_(i≥dJ) epsilon_i)≤1.000001. For d=4..7, twice that sum is at most 64·7·(4/3)4^(−17), since dJ≥24. For d=8..11 it is at most 64·11·(8/7)8^(−13). Each is below 1/1000001; exp(u)≤1/(1−u) suffices. At all intervening levels positive support follows from S≥J+1: the smallest capacity after any divisions is at least the integer scale times J+1, and each width at most that scale times J+1.

The far cutoff gives X−S≤tau S+R J+3+2tau. Each terminal log step costs at most (1+J²/S)/(S(1−J²/S²)). Here tau≤1/16, tau J≤3/(2d)≤3/8, R≤17/16. Thus the spread's logarithm is at most
$$
 10^{-6}+
 \frac{1/16+(3/8)/24+(17/16)/24+
 (17/16)32/576+(25/8)/24+(25/8)/576}{1-1/576}<0.33 .
$$
This also accounts for E. In both scale cases the projective spread is ≤rho=19/10, since exp(0.64)<1.9; this inequality follows by summing terms through degree 4 and bounding the rest by (0.64)^5/[120(1−0.64/6)].

## Uniform payment using all d−2 static slots

For a center t=s,...,x−2 in the signed telescope, every smaller sibling capacity a is ≤ceil((t+1)/d)≤x/d+1. We have x/s<25/16, since R(1+p/s)≤(3/2)(25/24). For each i=p,p+1, every middle size m≥s satisfies
$$ F_i(m) ≥ (576/257)^p F_i(a). $$
In fact on positive support cloning from a to s telescopes to F_i(s)/F_i(a)≥product_(r=0)^(i−1)(s+r)/(a+r)≥[s/(a+i−1)]^i. The denominator is at most (25/64+1/18)s=257s/576 since (p+1)/s≤1/18. On zero support the inequality holds directly. Also if h=F_i then for each t in the stated range deletion telescopes backwards to
$$h(t)/h(s)≤product_(r=0)^(i−1)(t−r)/(s−r)≤[1+(x−s)/(s−p)]^{p+1}≤(73/46)^{p+1}.$$
These are inequalities on even-host values justified by optimality at the strictly smaller widths only.

Keep any one static slot m with the two movers. Let K_h,K_mix,K_g be the three coefficients of the local pair determinant at t+1; they are nonnegative. The degree-one coefficient of the three-slot gain has the exact t-summand
$$
 \frac{h(s)h(x−1)}{h(t)h(t+1)}
       h(m) [K_{mix}+(r_m+r_s+r_{x−1}−r_t−r_{t+1})K_h].
$$
Here h=F_p, g=F_(p+1) and r=g/h. Degree two is the identical formula with h,g switched. These are telescoping representations separately for each coefficient, so their t-summands need not come from one rational-function normalization. Monotone r is increasing in the first orientation, decreasing in the second. The bracket multiplier is ≥(2−rho)r_m/rho in either orientation: in the first use 2r_s−r_x, in the second 2r_x−r_s. The extreme degrees are ordinary scalar telescopes. Hence every degree of the three-slot gain is bounded below, term by term, by (1/19)(46/73)^(p+1) times the corresponding coefficient in (F_p(m)+zF_(p+1)(m)) K. Multiply by the other d−3 static factors; their coefficients are nonnegative and they do not change in the transfer. All d−2 middle factors dominate their corresponding local factors by (576/257)^p, as shown above. The resulting product gain dominates the entire local polynomial M K since
$$ (576/257)^{2p} ≥ 19(73/46)^{p+1} $$
for p≥3. It suffices to compare positive integers at p=3 and the successive ratio (576/257)^2>73/46. With M K≥W_G the sum in t pays all within-child losses. This proves the single tail estimate simultaneously for every residue and every permitted middle configuration. The proof is by the coordinator and uses the earlier independent telescope, clone/deletion, and local lemmas.
