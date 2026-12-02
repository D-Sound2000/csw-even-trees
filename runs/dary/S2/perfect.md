# Perfect even targets are finitely extremal for all bounded arities

**Proposed partial theorem.** For every d≥2, integer h≥0, n≥k=d^h and every rooted unordered n-leaf tree of outdegrees 2,…,d at its internal vertices, c(E_k^d,T)≤c(E_k^d,E_n^d). The same count inequality for n<k is automatic. There is no assertion of uniqueness. At d=2 use the binary CSW theorem. At d≥3 the following proof uses only finite counts (and the already established d-star case of branch C). Its underlying root-partition reduction was supplied as a hypothesis by Dhruv and proved by branch B. The finite curvature estimates and induction on powers are AI mathematical work by structural worker S2, building on A’s noncarry calculation and the coordinator’s concentration lemma. This is a candidate for independent review.

Fix d≥3. Set f_i(x)=c(E_i^d,E_x^d) for x≥1 and f_i(0)=0. Let
U_i(x)=f_i(x+1)−f_i(x), W_i(x)=U_i(x+1)−U_i(x) (x≥0),
K_i(m)=f_i(m)^2−f_i(m−1)f_i(m+1) (m≥1).
The verified root recurrence gives f_{di}(n)=Σ f_{di}(a)+Π f_i(a) on the balanced d-tuple of child capacities a of sum n. At any other padded partition this RHS gives its balanced-child score. All U_i,W_i are nonnegative by the balanced-table convexity proof (for i=1, U_1=1,W_1=0). In fact U_i is superadditive for i≥2, so f_i(x+y)≥f_i(x)+f_i(y)+yU_i(x) by summation; these unconditional facts are reproduced in coordinator/growth.md. Every f_i is positive for x≥i: the even-tree counts are nondecreasing by nesting (deleting one leaf along a longest recursively larger branch yields the preceding even host) and f_i(i)=1. For x<i the value is zero.

For m=dq+r, 0≤r<d, define
* if r>0, M_i(m)=f_i(q)^(d−r−1) f_i(q+1)^(r−1);
* if r=0, M_i(m)=f_i(q)^(d−2).

An exponent zero always gives one. Two increment choices in the balanced d-tuple give
* W_{di}(m−1)=M_i(m)U_i(q)^2 when r>0;
* W_{di}(m−1)=W_{di}(q−1)+f_i(q)^(d−1) W_i(q−1) when r=0.

For the first, increment two distinct children q to q+1; their changes in contained terms cancel under second differences, and the crossing product supplies exactly two factors U_i(q). For the second, view both increments as applied to the same child q−1→q→q+1 while the d−1 siblings remain q. All formulas hold even when some crossing counts vanish; the carry case has q≥1.

## Two curvature bounds

For i a power of d we establish the following, whenever its own and the preceding power's finite extremality are available:
1. K_i(m)≥0.
2. M_i(m)K_i(m)≥W_{di}(m−1).
3. f_i(m)^(d−2) K_i(m) ≥ 2 W_{di}(m−1).

At i=1, K_1(m)=1. With r>0, W_d(m−1)=M_1(m). At r=0, W_d(m−1)=W_d(q−1); by induction on m, the latter ≤q^(d−2)/2. Thus (1,2) hold. Here and subsequently, (3) follows directly from (1,2) whenever f_i(m)≥2 times each base whose positive exponent occurs in M_i(m). This inequality follows from the within-child portion of the balanced recurrence for i≥2, or from m being the sum of child sizes for i=1. If r=0 or 1 the only multiplier base needed is f_i(q); there are at least d−1 children of size ≥q. For r≥2 there are at least two of size q+1. In particular f_i(m)^(d−2)≥2M_i(m), since d−2≥1.

Take p=dh, where h is an earlier positive target width (the letter h here denotes p/d). Assume (1–3) for h and finite extremality at p and h. We prove (1–3) for p by additional strong induction on m.

For any already extremal target i, double-count successful subsets after deleting each leaf and after duplicating an individual leaf into two. These operations are permitted in the bounded-degree class. Deletion of an unselected leaf preserves a copy. Leaf duplication gives one lift for each unselected position and two for a selected position; the lifts using one twin are distinct. Extremality at the new host size then gives
m U_i(m)≥i f_i(m), and m U_i(m−1)≤i f_i(m).
Consequently when m≥i and f_i(m)>0,
U_i(m)/f_i(m)≤i/(m+1−i),
U_i(m−1)/f_i(m)≥i/(m−1+i) whenever m≥2.
The last bound follows from (m−1)U_i(m−1)≥i f_i(m−1). No such estimate at the larger target dp is used. The first inequality at m=0 is interpreted by its original direct domain m≥1.

**Noncarry.** Suppose m=dq+r, 1≤r≤d−1. Across the three rows m−1,m,m+1, the contained count is linear, W−B,W,W+B with A=f_p(q), B=U_p(q), W=dA+rB. The crossing counts are C/R,C,CR when g=f_h(q)>0 with R=f_h(q+1)/g≥1. Expansion gives
K_p(m)=B²+C(R−1/R)B−C(R+1/R−2)W.
If q≤p−2 then A=B=0 and K_p≥0: the crossing part is geometric when g>0; when g=0 at most the last endpoint can be nonzero (all three are from the same closed block). Thus K_p≥B². If q=p−1 then g>0, A=0 and B=1. By deletion, (R−1)/(R+1)≤h/(2q+2−h)≤1/r because (r+1)h≤dh=p≤2(q+1). This gives B≥W(R−1)/(R+1). If q≥p and A>0, cloning yields B/W≥h/(q+rh) while deletion yields (R−1)/(R+1)≤h/(2q+2−h). Since q≥(r+1)h−2 the desired order holds. In all cases K_p≥B², proving (1,2); (3) follows.

**Carry.** For m=dq let A=f_p(q), g=f_h(q), B_−=U_p(q−1), B_+=U_p(q), b_−=U_h(q−1), b_+=U_h(q). Write W_p=W_p(q−1), W_h=W_h(q−1). At m the count is dA+g^d and its two immediate increments are B_±+g^(d−1)b_±. Use K=U_−U_+−f W at the central index. Expanding gives
K_p(m)=g^(2d−2)K_h(q)−g^d W_p
 + B_−B_+−dA W_p
 +g^(d−1)(B_− b_+ + B_+ b_− − dA W_h).
The first two terms together are ≥g^d W_p by (3) at target h. If g=0 the inequality still follows by multiplication by g^d. Also g^d≥d! A: each leaf subset inducing E_p canonically gives an unordered family of d disjoint h-leaf subsets inducing E_h, its top branches. The union recovers the subset; taking every ordering yields the bound.

The final parenthesis is nonnegative. If A=0 this is direct. Otherwise q≥p and g>0. By K_h(q)≥0 we have W_h ≤ b_− b_+/g. If either b is zero this gives W_h=0. If both are positive, division and the two growth estimates imply
g B_−/(A b_−)≥ d q/(q+p−1), and
g B_+/(A b_+)≥ d(q+1−h)/q.
Their sum is at least d: the first is at least d/2 and the second at least d−1 because q≥dh. Therefore the remaining terms give
K_p(m) ≥ B_−B_+ +(g^d−dA)W_p ≥ B_−B_+ + A W_p ≥0.

To prove (2), multiply by A^(d−2). At the smaller host q, (3) for the current target p gives W_{dp}(q−1)≤ A^(d−2) K_p(q)/2≤A^(d−2) B_−B_+/2 since K_p(q)=B_−B_+−A W_p. Thus the resulting lower bound is at least W_{dp}(q−1)+A^(d−1)W_p=W_{dp}(m−1). None of these steps divides by A. This finishes the carry and the two inductions for the curvature estimates.

## From curvature to extremality at target dp

Suppose p≥d, with f=f_p extremal and satisfying (1,2). For a full root with even children of sizes a_i the score at dp is Σ f_{dp}(a_i)+Π f(a_i). A zero or undersized slot s<p makes the crossing product zero, and superadditivity bounds the result by f_{dp}(n). Otherwise write s=min a_i, x=max a_i, y=n−x. If x−s≤1 the root is already centered.

Use the following far-root alternative when x ≥ p(s+p)/(p−1/(d−1)). Move one leaf from x to s. The relative gain of the crossing product P is at least
(1+p/s)(1−p/x)−1 = (p−p(s+p)/x)/s ≥1/((d−1)s)≥1/y.
The product factors used are valid by cloning and deletion at p; positive support holds. If the full score falls under this move, P ≤ y U_{dp}(x) since U_{dp}(s)≥0. The other contained child counts total at most f_{dp}(y); hence the original score is at most f_{dp}(x)+f_{dp}(y)+yU_{dp}(x)≤f_{dp}(n). Otherwise the move is allowed.

In the remaining regime x < p(s+p)/(p−1/(d−1)), we prove that moving one leaf never lowers the score. If x<dp the within-child loss is zero; then scalar log-concavity (1) suffices. Assume x≥dp. For each t=s,…,x−2 we establish
f(s)^(d−1) ≥ f(t) M_p(t+1).
By (1), the product at a vector of nonnegative capacities is maximized at equalized capacities, at any fixed sum (iterate Robin Hood transfers for scalar log-concave sequences, with zero cases immediate). By monotonicity, it suffices that the sum of t and the d−2 multiplier indices in M_p(t+1) is ≤(d−1)s.

When d=3 this sum is t+floor((t+2)/3)≤x−2+floor(x/3). From comparability, s>x−p−x/(2p)≥2x/3−3/2 at x≥3p, p≥3. If 2s<x−2+floor(x/3) then 2s≤4x/3−3, a contradiction. When d≥4, p≥d, comparability gives s>x−p−x/((d−1)p)≥2x/d+2; the latter holds at x=dp since (d−3)p−d/(d−1)≥2 and the gap is increasing thereafter. Thus s≥2 ceil(x/d). Every multiplier index is ≤ceil(x/d). The desired sum is ≤(2d−2)ceil(x/d)≤(d−1)s.

Finally f(s)>0, and all higher counts are positive. The crossing gain on the two moving factors telescopes exactly into
f(x−1)f(s) Σ_{t=s}^{x−2} K_p(t+1)/(f(t)f(t+1)).
Each of the other d−2 factors is at least f(s). Since f(x−1)≥f(t+1), each summand of full crossing gain is at least
[f(s)^(d−1)/f(t)] K_p(t+1) ≥ M_p(t+1) K_p(t+1) ≥ W_{dp}(t).
These cover the entire within-child loss U_{dp}(x−1)−U_{dp}(s). Thus each noncentered partition is either directly bounded or can undergo an inward move of weakly increasing score. Repetition strictly decreases the sum of the squared capacities and terminates at a bounded partition. Strong induction on arbitrary host size with child target p already extremal and the within-child dp counts on strictly smaller hosts now proves extremality at dp. This induction includes all allowed lower-degree hosts through padded slots.

**Closure.** P(1) is trivial. P(d) follows from branch C's reviewed all-star result. Applying the curvature step with i=1 gives the base bounds; the inheritance from 1 to d uses only the established P(1),P(d). Apply the partition argument to obtain P(d²), inherit the curvature estimates at d², and continue. More generally, any seed p≥d for which P(p) and bounds (1–3) hold has extremal targets p d^a for all a≥0, by the same two steps. For d=3 the partition argument requires only p≥2; for arbitrary d≥4 smaller p may be admissible after separately checking the simple capacity-sum inequality. Mixed target sizes with different child widths require a different determinant estimate.
