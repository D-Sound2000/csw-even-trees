Combined mathematical candidate for distinct subclaims; please distinguish verdicts for each. Operational archived evidence: A/report.md, frontier/d3-t15, frontier/dense-3-5-2, E2/exact-runs.tar.gz. These artifacts are fixed by Git revision ea1189e63fb95ce7c2d5921c0f062c709c078881.

## S2/perfect.md SHA256 d2c582637ce626591c48eb430c3b0e46eac87737a407bd5c5a3f42fd9aff0afa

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

## coordinator/seed-two.md SHA256 926e0a312894c3faae94c8ad3e1283606f99887a2f95807c87655546135dd352

# A second seed for homogeneous target-size propagation
Conditional on the homogeneous induction in S2, this proves finite extremality at every k=2d^h (d≥3, all h≥0). The E_2 pattern is the cherry for every allowed degree. Its count in every host of size m is f(m)=m(m−1)/2. For each m≥1 its centered determinant K(m)=f(m)^2−f(m−1)f(m+1)=f(m) by expansion. Let H=F_{2d} and W(m−1)=H(m+1)−2H(m)+H(m−1).
Write m=da+r, 0≤r<d. Define M=f(a)^(d−r−1) f(a+1)^(r−1) for r>0, and M=f(a)^(d−2) for r=0, with exponent zero giving one. We prove simultaneously
    M K(m)≥W(m−1),              f(m)^(d−2)K(m)≥2W(m−1).
In noncarry rows W=M a² by differencing the two distinct slots, as Δf(a)=a. If a≥1 then f(m)≥a² for m≥da. Also f(m)≥2 f(a+1) for m≥3a (by expansion); the extra inequality follows since d−2≥1 and M≤f(a+1)^(d−2). At a=0 the difference W vanishes. In carry rows m=da≥d the exact formula is W(m−1)=W(a−1)+f(a)^(d−1), since the changed slot has second difference one. Host induction gives W(a−1)≤f(a)^(d−1)/2. As f(da)≥2 f(a), both claimed bounds now follow, including f(a)=0. Support, monotonicity and log concavity hold directly.
The arbitrary-host inequality for the seed k=2 follows from the constant pair count, and the first multiplication k=2d is already included in the reviewed first-window theorem. For the later comparisons p≥2d meets the S2 sufficient comparable-range threshold p≥d. At the first propagation of the determinant from q=2 to p=2d, the curvature argument uses seed inequalities and child extremality, with the source proof required to include q=2 when applying clone/deletion bounds. The exact remaining conditions are fixed by the referenced S2 manuscript. This note by the coordinator is an additional seed proof; it is not an independent review.

## frontier/theorem.md SHA256 2c020694aa23d9dd7a798dd5fb7d1ab03a7619ac03209a1c3fbecdeae6615c38

# A finite certificate can propagate an entire deletion strip
November 30, 2026. The coordinator derived the cutoff and a lifting argument using the first-window hierarchical allocation theorem by S and its independently reviewed coefficient argument. Dhruv directed this research toward induction in arbitrarily large target sizes. No assumption that the original conjecture is true is used.

**Criterion.** Fix d≥3 and t≥0. Put Q=floor(t/(d−1))+1 and N=dQ+t. Assume (i) finite extremality in the complete box of hosts of size at most N, and (ii) the following finite tests on the genuine even-host counts F, independently of assumption (i). For each q=Q,...,dQ−1 form f=F_q and g=F_{q+1} on m=0,...,M=q+1+t. Check that f,g are nondecreasing, that f(m)g(m+1)−g(m)f(m+1)≥0 for 0≤m<M, and that for M≥a≥b+2≥2 the polynomial
  (f(a−1)+z g(a−1))(f(b+1)+z g(b+1))−(f(a)+z g(a))(f(b)+z g(b))
has nonnegative coefficients. Then every rooted d-ary host with 1≤k≤n and n−k≤t satisfies the original extremal inequality.

**Building the comparison functions.** Any k≥dQ can be written with a depth h≥1 and q=floor(k/d^h) in [Q,dQ−1], by taking the largest h with d^h Q≤k. The bottom target sizes are q,q+1. Extend f,g to m>M by their constant end values. This preserves scalar monotonicity and all the tested comparisons: if a>M while the smaller index is below M, the difference is the constant polynomial at M times a nonnegative increment. The adjacent ratio comparisons imply the ratio order for all pairs wherever f>0; it extends through zeros because f vanishes precisely below q, g below q+1. Thus the bottom two functions have strong coefficientwise log concavity and ordered ratios on all capacities.

At depth zero set U(0,q;m)=f(m), U(0,q+1;m)=g(m). At level l use target widths d^l q≤j≤d^l(q+1). For j=dp+b, use balanced d capacities v of sum m and take coefficient b of the product of U(l−1,p;v_i)+z U(l−1,p+1;v_i). At the upper endpoint use just the product of the upper endpoint below. These nonnegative functions are nondecreasing in m and positive precisely for m≥j: sort both balanced vectors of capacities/target widths and match coordinatewise. At any intermediate level, each adjacent pair U(l,j),U(l,j+1) has the same strong coefficientwise log concavity and ratio order. To see this apply the coefficient comparison and changing-child expansion in B2/strong.md at a single level, using only the two properties of the preceding pair, its monotonicity and its interval support. Both consecutive functions are consecutive coefficients of the same product, including the carry, where the next count is its top coefficient. The top endpoint also has scalar log concavity from its last adjacent pair. For a fixed parent width j, its crossing score in these functions on an arbitrary capacity vector is at most U(l,j;m): pairwise balancing is coefficientwise nondecreasing by the preceding pair inequality, multiplying by the other nonnegative factors and taking the required coefficient. With all children at the upper-endpoint size this uses scalar log concavity. Terminates by decreasing the sum of squares.

**Returning to genuine hosts.** For any l and admissible target width j, prove for j≤m≤j+t both (a) U(l,j;m)=F_j(m) and (b) extremality against every host on m leaves. At the terminal level this follows from (i), the definitions and M≤N. For (a) at a higher level, any even child has size at most ceil((j+t)/d)<j: indeed t≤(d−1)Q−1, j≥dQ and j≥3. Thus every qualifying copy crosses. In every supported allocation each child's deficit is nonnegative and at most t. Both genuine and auxiliary counts vanish below support, so even on formally included assignments outside the band the product is zero. The level induction yields (a).
For (b) also induct on m within the level. Whenever a crossing copy is possible, all d branches participate and their widths lower-bound the host child sizes. No child can simultaneously hold j leaves: if it did, the other d−1 children would already have at least (d−1)floor(j/d)≥(d−1)Q>t leaves. Hence there are only crossing copies. By level induction the supporting products are bounded by the previous U functions; the balancing comparison proves the claim. If there is no crossing, each child of capacity c≥j in which a copy can lie has smaller host size and c−j≤t. By host induction its count is at most F_j(c); by the previously reviewed unconditional superadditivity in the capacity of F_j, their sum is at most F_j(m). This includes degree below d and capacity-zero padding. The argument works independently of where crossings are lost and never requires a general all-host inequality outside the strip. Finally, k<dQ lies within the finite host bound N. This proves the criterion.

**Ternary instance.** d=3,t=15 gives Q=8,N=39. The independently replayed scan in A proves the larger finite box n≤42. terminal.py checks q=8,...,23 up to q+16. Exact inputs and outputs are in d3-t15, with a reproducible driver. This gives a new infinite strip for all ternary target sizes and all 0≤n−k≤15, pending independent review. The terminal hypotheses are sufficient. A failed determinant would not disprove the conjecture.

## frontier/localization.md SHA256 9250306231f284fdd7a4506140c284aaa304f7c3bb8933853eb5b08bfec0b494

# Linear localization of any counterexample in a ternary deletion strip

**Theorem.** Let t≥0 be an integer, Q=max(1,ceil(2t/3)), N=3Q+t. Finite extremality holds for every ternary host, every target k and 0≤n−k≤t if and only if it holds throughout that same strip with n≤N. Thus a failure anywhere in the strip forces one on at most 3ceil(2t/3)+t leaves for t≥1. This is a necessary and sufficient finite decision for each entire strip, with no additional unbounded input. The main conjecture still quantifies over all t.

**Capacity-restricted result.** For every j≥1 set C(j)=ceil(5(j+1)/2). On the interval 0≤m≤C(j) the actual ternary even-host pair (F_j(m),F_{j+1}(m)) has the ordered-ratio and strong coefficientwise two-capacity comparisons used in theorem.md. Nondecreasing entries and support are already known. For 1≤j≤10 these are fixed integer checks from the root recurrence in terminal.py, using dense.py 3 5 2. For j≥11 we have C(j)≤3(j−1). Hence for every m≤C(j) all balanced children have size ≤j−1: a qualifying j- or (j+1)-copy cannot be wholly inside one child. Both columns therefore exactly equal consecutive coefficients of the product of their lower-column pairs on every needed capacity, including a residue carry. With p=floor(j/3) all these child capacities are at most ceil(C(j)/3)≤C(p), since j+1≤3(p+1). Apply the ordered sibling coefficient argument and changing-child comparison of B2/strong.md inductively to the smaller pair. Equivalently extend that smaller pair constantly outside its certified interval, as in theorem.md, then apply the comparison to its pure crossing lift, which agrees with the two genuine columns on the required interval. All three residues of j and every base/support boundary are covered.

**Strip localization.** The proof of theorem.md works with any Q≥1 such that 2Q>t, and requires the finite box assumption only at a terminal pair j=q,q+1 for q=Q,...,3Q−1 and at k<3Q. In each case only capacities m with 0≤m−j≤t are used for testing all-host extremality. Thus the finite box may itself be intersected with the strip. Here 2Q>t for t≥1 (also for t=0). Every terminal testing interval up to q+1+t lies within C(q), because t≤3Q/2≤3(q+1)/2. The capacity-restricted result proves *all* terminal comparisons with a single fixed ten-column certificate independent of t. Applying the strip criterion now gives the theorem; the converse is immediate.
A test over n≤N inside the strip can be run on all unordered shapes, or by root partitions. For a subset-count root test on the bounded strip, every nonzero crossing product has only nonnegative deficits summing to the parent deficit; contained copies likewise have smaller nonnegative deficit. Induction on host size therefore reduces the finite interval test to partitions with even children. This is a finite computation for each t, not one computation for all t.

**Root-score corollary.** For any k=3p+b with p≥1 and k≥3, when t=n−k<2p and p+1+t≤C(p), every padded root split with even children has score ≤F_k(n). If it can cross, every capacity is ≤p+1+t and within-child coexistence would require t≥2p. The preceding pair comparisons then balance the vector. At a split without crossing, superadditivity settles it. The balanced n-host has no contained contribution in this regime (and a nonnegative contained contribution would only strengthen the bound). This is unconditional for root scores, and therefore constrains any first failure without assuming arbitrary smaller hosts are extremal. The all-host strip assertion above deals separately with inherited violations.

Derived by the coordinator from the prior hierarchical theorem and the owner's request for a target-size mechanism. No claim of external review or priority.

## frontier/terminal.py SHA256 7b220188d0e3495b768715b97d0669b2c25149c3eba108d6eeec4e3b4201bd77

def even_table(d, width, cap):
    table = [[0] * (width+1) for _ in range(cap+1)]
    for n in range(cap+1):
        table[n][0] = 1
        table[n][1] = n
        sizes = [n//d] * (d-n%d) + [(n//d)+1] * (n%d)
        for j in range(2,min(width,n)+1):
            p, b = j//d, j%d
            coefficients = [1] + [0] * b
            total = 0
            for a in sizes:
                total += table[a][j]
                low = table[a][p]
                high = table[a][p+1]
                for i in range(b,0,-1):
                    coefficients[i] = low*coefficients[i] + high*coefficients[i-1]
                coefficients[0] = coefficients[0] * low
            table[n][j] = total + coefficients[b]
    return table

def solve(data):
    d,t,q = data['d'],data['t'],data['q']
    cap = q+1+t
    tab = even_table(d,q+1,cap)
    pair_checks = 0
    for b in range(cap):
        f,g = tab[b][q],tab[b][q+1]
        f1,g1 = tab[b+1][q],tab[b+1][q+1]
        if min(f1-f,g1-g,f*g1-g*f1)<0:
            return {'failed':'monotone or TP2','b':b}
        for a in range(b+2,cap+1):
            h,l = tab[a][q],tab[a][q+1]
            h0,l0 = tab[a-1][q],tab[a-1][q+1]
            gains = [h0*f1-h*f,h0*g1+l0*f1-h*g-l*f,l0*g1-l*g]
            if min(gains)<0:
                return {'failed':'strong comparison','a':a,'b':b,'gains':gains}
            pair_checks += 1
    return {'d':d,'t':t,'q':q,'capacity':cap,'tp2_adjacent':cap,'pair_checks':pair_checks,'status':'pass'}

## frontier/dense.py SHA256 d1273cb6cefee7a7f8053dcba6fc04460fffb08d3aa11bf02299e21602bc6a8a

"""Replay a finite base for capacity-restricted log concavity, with optional live collection."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent
root=base.parents[2]
parser=argparse.ArgumentParser()
parser.add_argument('d',type=int)
parser.add_argument('numerator',type=int)
parser.add_argument('denominator',type=int)
parser.add_argument('--live',action='store_true')
args=parser.parse_args()
d,P,Q=args.d,args.numerator,args.denominator
assert Q<P<d*Q
J=(d*Q+P+(d*Q-P)-1)//(d*Q-P)
folder=base/f'dense-{d}-{P}-{Q}'
if args.live: folder.mkdir(exist_ok=False)
for j in range(1,J):
    cap=(P*(j+1)+Q-1)//Q
    body=json.dumps({'d':d,'q':j,'t':cap-j-1}).encode()
    stem=folder/str(j)
    if args.live: stem.with_suffix('.input.json').write_bytes(body)
    else: assert stem.with_suffix('.input.json').read_bytes()==body
    cmd=[sys.executable,str(root/'execute.py'),str(base/'terminal.py'),'--seconds','30','--steps','2000000']
    if args.live: cmd.extend(['--run-dir',str(base.parent)])
    proc=subprocess.run(cmd,input=body,capture_output=True,timeout=40)
    for ext,data in [('.out',proc.stdout),('.err',proc.stderr),('.exit',str(proc.returncode).encode())]:
        if args.live: stem.with_suffix(ext).write_bytes(data)
        else: assert stem.with_suffix(ext).read_bytes()==data
    if proc.returncode or json.loads(proc.stdout).get('status')!='pass':
        sys.exit(f'Not certified at j={j}: {proc.stdout!r} {proc.stderr!r}')
print(f'PASS d={d}, slope={P}/{Q}, base j=1..{J-1}')

## E2/BLOCK_THEOREM.md SHA256 902044ada318ae40cae7a0ae39c5627f0f7f76c60d4b2791cedb55f95772fb7c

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

## E2/block.py SHA256 41295ede44560e1e7798037637c383cded5851918b57bd00fbe869bce7ac044a

def solve(data):
    lo,hi=data
    N=(8*(hi+3)-1)//5
    f3=[0]*(N+1)
    f4=[0]*(N+1)
    f10=[0]*(N+1)
    f11=[0]*(N+1)
    f12=[0]*(N+1)
    for n in range(2,N+1):
        a=n//3
        c=(n+2)//3
        b=n-a-c
        f3[n]=f3[a]+f3[b]+f3[c]+a*b*c
        f4[n]=f4[a]+f4[b]+f4[c]+(n-3)*a*b*c//2
        aa,ab,ac=f3[a],f3[b],f3[c]
        ba,bb,bc=f4[a],f4[b],f4[c]
        f10[n]=f10[a]+f10[b]+f10[c]+ba*ab*ac+aa*bb*ac+aa*ab*bc
        f11[n]=f11[a]+f11[b]+f11[c]+aa*bb*bc+ba*ab*bc+ba*bb*ac
        f12[n]=f12[a]+f12[b]+f12[c]+ba*bb*bc
    bad=[]
    counts=[0,0,0]
    mins=[None,None,None]
    for s in range(lo,hi+1):
        xmax=(8*(s+3)-1)//5
        for x in range(s+2,xmax+1):
            pure3=f3[s+1]*f3[x-1]-f3[s]*f3[x]
            pure4=f4[s+1]*f4[x-1]-f4[s]*f4[x]
            mixed=f3[s+1]*f4[x-1]+f4[s+1]*f3[x-1]-f3[s]*f4[x]-f4[s]*f3[x]
            if min(pure3,pure4,mixed)<0 and len(bad)<4:
                bad.append(["coefficient",s,x,pure3,pure4,mixed])
            gains=[f4[s]*pure3+f3[s]*mixed,f3[s]*pure4+f4[s]*mixed,f4[s]*pure4]
            for i in range(3):
                if i==2 and (s<4 or 7*x>=8*(s+4)):
                    continue
                T=[f10,f11,f12][i]
                net=gains[i]+T[s+1]+T[x-1]-T[s]-T[x]
                counts[i]=counts[i]+1
                if mins[i] is None or net<mins[i][0]:
                    mins[i]=[net,s,x]
                if net<0 and len(bad)<4:
                    bad.append(["full",i,s,x,net])
    return {"s":[lo,hi],"counts":counts,"minimum_net":mins,"bad":bad}

## E2/constants.py SHA256 c6fea1c0ca465847195e82c2ce28655d54f334c5de739709e33d15bfaa850fa2

def solve(S):
    # Each candidate lower coefficient has denominator 18*S^6.
    low=(S-3)**6
    high=(S+2)**2*S**4
    pair3=18*(9*low-8*high)
    pair4=18*16*low-260*high
    mixed=9*24*low-202*high
    coeff=min(pair3,pair4,mixed)
    num=coeff*(S-3)**4
    den=18*S**10
    # (t+4)/(3s) ≤ (8S+44)/(15S).
    lhs=num*(15*S)**8
    rhs=32*(8*S+44)**8*den
    return {"S":S,"proof_margin_positive":lhs>rhs,"squared_ratios_valid":8*S+44<15*S,"mixed_monotone":36*9*low>130*high,"cross_lower_numerator":num,"cross_lower_denominator":den,"excess_after_clearing":lhs-rhs}

## E2/block-jobs.json SHA256 b9d720e285c579a9093e046e948e0e2c3e9ea495379820674534e57a2f77cd3d

[[3, 8], [9, 14], [15, 20], [21, 26], [27, 32], [33, 38], [39, 44], [45, 50], [51, 56], [57, 62], [63, 68], [69, 74], [75, 80], [81, 86], [87, 92], [93, 98], [99, 104], [105, 110], [111, 116], [117, 122], [123, 128], [129, 134], [135, 140], [141, 146], [147, 152], [153, 158], [159, 164], [165, 170], [171, 176], [177, 182], [183, 188], [189, 194], [195, 200], [201, 206], [207, 212], [213, 218], [219, 224], [225, 230], [231, 236], [237, 242], [243, 248], [249, 254], [255, 260], [261, 266], [267, 272], [273, 278], [279, 284], [285, 290], [291, 296], [297, 302], [303, 308], [309, 314], [315, 320], [321, 326], [327, 332], [333, 338], [339, 344], [345, 350], [351, 356], [357, 362], [363, 368], [369, 374], [375, 380], [381, 386], [387, 392], [393, 398], [399, 404], [405, 410], [411, 416], [417, 422], [423, 428], [429, 434], [435, 440], [441, 446], [447, 452], [453, 458], [459, 464], [465, 470], [471, 476], [477, 482], [483, 488], [489, 494], [495, 500], [501, 506], [507, 511]]
## E2/REPORT.md SHA256 5777606ae15e72cab000b0a62795a56557357fb925dac04ba98b0600ae906f9e

# E2 research receipt, 30 November 2026

The owner directed the ternary block and general induction test. The E2 computational worker derived two proof candidates: BLOCK_THEOREM.md covers ternary k=10,11,12 for all n and all permitted hosts; EFFECTIVE.md gives a computable decision for each specified pair (arity d, target cap K), terminating with either full certification up through K or an explicit smaller-width original counterexample. The latter proof supplies no single finite decision for all d,K. Neither candidate has undergone fresh independent review when handed off.

There are four exact computational groups (700 successful guarded jobs, zero failed executions). The raw inputs, outputs, exit status and stderr are in exact-runs.tar.gz; exact-runs.index.json fixes the archive's SHA-256 and every program's digest. Every program used 30 seconds and 2,000,000 bounded interpreter steps per job; the pipelines completed below those ceilings. batch.py ran the active jobs from the four *-jobs.json manifests. capture.py packs exact job evidence and replay.py verifies it. From a clean checkout execute python3 runs/dary/E2/replay.py block-certificate and python3 runs/dary/E2/replay.py constants-check for all 86 mathematical certificate jobs; the coordinator owns the clean independent replay.

* block.py: 85 batches covering exactly 3≤s≤511, x≥s+2 and 5x<8(s+3) for k=10,11; 4≤s≤511 and 7x<8(s+4) for k=12. 80,117 / 80,117 / 20,212 full-score comparisons after coefficientwise proof that m=s is worst. Minima 0 / 1 / 4; zero negatives.
* constants.py: exact large-s margin at S=512; both derivative and power comparisons pass.
* diagnostic.py: 285 jobs testing transfer and individual telescoped gain versus within-branch loss. For k=10,11,12, s=3..60, all s≤m≤x; for k=10,11,12,13,14,15,16,18, s=61..180, m=s. In all cases x is every near-region integer between s+2 and the far threshold, exclusively at the upper end. Comparisons per k in that order are 29,358, 29,358, 5,312, 6,694, 6,694, 2,087, 5,420, 1,915. No transfer or pointwise telescope failure.
* occupied.py: 329 jobs, 40,486 two-level regroupings across every padded noncentered root partition with at least two nonempty primary branches; n≤54 and the fixed (n,k) list in occupation-jobs.json. The list tests k=10,11,12,13,14,15,18 whenever k≤n and also k=n−1≥10. No decreases individually at 3,5,7,9 occupied grandchild cells. This is finite evidence for the structural worker; its universal analogue remains an open obligation. Full-score and bucket gains are separate predicates.

No original counterexample was found. The block and effectivity arguments need independent review of the child curvature recurrences, integer endpoints, transfer accounting, carry bound and use of actual source objects. A handwritten proof and exact certificate are separate from a review, a Lean formalization and the universal objective.

## I2/effective.md SHA256 b21cdbaab24d27baf259c1050a329529927d1e14b3766a7ff234e39c5b40cee3

# Computable fixed-column cutoffs for the even-child comparison

Derived by independent branch I2 on 30 November 2026 after auditing the coordinator's qualitative eventual-comparison theorem. Assumptions and domain are those of Conjecture 1.1 in the archived paper. The construction below needs no unknown oracle and may yield a very large cutoff. No specific numerical cutoff is claimed here.

**Theorem.** For integers d≥3 and k>d there is a uniform terminating algorithm, taking d,k as input, returning an integer N such that for every n≥N each padded d-tuple of even branch hosts with n leaves has score at most F_k(n)=c(E_k,E_n). Consequently one can decide the simultaneous all-host assertion for every target j≤K at fixed d,K: check finitely many root vectors in ascending target and host order. This assertion about a family is false as soon as one of the tested root inequalities fails, since that vector itself is a host; if all pass, the host induction is valid. This does not decide the unrestricted conjecture over unbounded d,K, nor claim an isolated column is decidable by this argument if a prerequisite column fails.

Write U_j=ΔF_j, W_j=Δ²F_j. Use a_j,L_j,H and M as in the R2 candidate, section on eventual comparison. All are explicitly computable rationals, and M>0 for k>d. We give rational upper bounds for the asymptotic errors that are effective through the second difference.

## 1. Balanced tables with a one-power error

For every j≥2 one can compute nonnegative rational constants C_j,D_j,G_j satisfying for every integer n≥1

    |F_j(n)−a_j n^j| ≤ C_j(n+1)^(j−1),
    |U_j(n)−j a_j n^(j−1)| ≤ D_j(n+1)^(j−2),
    W_j(n) ≤ L_j a_j n^(j−2)+G_j(n+1)^(j−3)    (j≥3).

For j=2, F_2=n(n−1)/2, U_2=n, W_2=1=L_2 a_2. Use F_0=1 and F_1=n, with U_0=0, U_1=1, W_0=W_1=0. All estimates that also have a zero argument extend by increasing their constants to cover the single exact value at 0. This extension uses the exact conventions on constants and zero functions for widths 0 and 1.

Here are details of a rational-operations algorithm for the constants. Process j in increasing order. Write n=dq+r and the balanced child arguments v=q or q+1. The exact recurrences for the three rows use one summand per distinct assignment of target widths i equal to floor(j/d) or ceil(j/d); widths zero have constant factor 1. For F_j the within part is a sum of d copies F_j(v). For U_j that part is U_j(q); each crossing product differentiates one designated slot via U_i(q). For W_j there are no within terms off a carry, and two designated slot factors change to first differences. At r=d−1 the sole within term is W_j(q), and the crossing sum replaces one factor by W_i(q). These identities hold from n≥2, and all earlier values can simply be tabulated from the base trees.

To bound residuals in a crossing product with known error envelopes, replace each factor by its leading polynomial in q or q+1. An absolute error bound for the product is the difference between the product of the absolute leading polynomials plus their individual error bounds and the product of the absolute leading polynomials. For an upper bound on terms containing W_i, all factors are nonnegative; directly substitute the positive upper envelopes and subtract the product of their leading terms. A factor identically zero contributes nothing. Replacing q+1 by q in a leading term changes it by a lower-degree polynomial. Bounding a polynomial of degree ≤h in absolute value by its coefficient one-norm times (q+1)^h makes every residual constant effective. All binomial coefficients, polynomials and finitely many residue classes here are computable. The inherited error in the *same* row is kept separate in the following estimates.

For F_j, at j≥3 the leading q^j coefficient from the within and crossing parts is d a_j+H=a_j d^j, so the residual is at most B(n+1)^(j−1) for a computed B. The inherited error is at most C_j Σ(v+1)^(j−1). The ratio of the latter sum without C_j to (n+1)^(j−1) tends to d^(2−j)<1. To produce an explicit threshold, choose rational d^(2−j)<h<1. For each residue the polynomial h(dq+r+1)^(j−1)−Σ(v+1)^(j−1) has positive leading coefficient. If its lower coefficients have absolute sum S and leading coefficient b>0, every q≥1+ceil(S/b) gives a nonnegative value. Taking all residues supplies a computable q0. Now C_j≥B/(1−h), increased to bound all finitely many n below the threshold by direct tabulation, closes the induction.

For U_j, the leading q^(j−1) coefficient is j a_j+H j/d=j a_j d^(j−1), by symmetry over the marked slot. Its residual is at most B'(n+1)^(j−2). The sole inherited error is D_j(q+1)^(j−2). For j≥3 its normalized coefficient tends to d^(2−j)<1; use the same polynomial-threshold procedure and base table as above.

For W_3, the target is a star when d≥3. The two-slot mixed difference off a carry is the sum of the remaining d−2 balanced child sizes, and on a carry W_3(n)=W_3(q). Thus W_3(n)≤(d−2)ceil(n/d) by induction. Its slope (d−2)/d equals L_3 a_3 from the mixed coefficient (including d=3), so G_3=d−2 works.

For j≥4 the off-carry leading coefficient in n is exactly L_j a_j. For a carry the coefficient, including the leading term of W_j(q), is ≤L_j a_j by the R2 carry inequality. Thus in a carry the leading difference is nonpositive and may be dropped when constructing the *upper* error polynomial; all remaining expressions have degree ≤j−3. Each child width i≥3 has an already-computed W_i upper error of degree i−3, and widths ≤2 are exact. Only G_j(q+1)^(j−3) is inherited. Its ratio to G_j(n+1)^(j−3) tends to d^(3−j)<1, giving G_j by the same finite polynomial-threshold argument. This completes all inductions without any unknown limiting convergence time.

## 2. An effective neighborhood of the center

Write m=n/d, let s and x be smallest and largest parts with x≥s+2, and let t run from s to x−2. The transfer gain is the sum of the R2 two-slot kernel over t. Construct the following rational polynomial in d real variables u=t/m, v=s/m, and the other d−2 normalized branch sizes w_l. For each distinct width assignment (i,h,i_3,...,i_d), with i assigned to the t slot and h to the s slot, include

    (∏ a_width) [ih u^(i−1) v^(h−1) − L_i u^(i−2) v^h] ∏_{l≥3} w_l^i_l .

The term involving L_i is zero when i=1 and is omitted before forming exponents. Add −a_k L_k u^(k−2) for the within-branch loss. Call the resulting polynomial Q. At the all-ones vector its value is H M>0, by the audited margin. Simple interval arithmetic on successively halved rational boxes [1−ρ,1+ρ]^d must find 0<ρ≤1/2 and a rational g>0 certifying Q≥g on the box, by continuity and the strictly positive central value.

For the true unnormalized kernel, section 1 gives a lower bound m^(k−2) Q−B_1 m^(k−3) whenever m≥1 and all arguments are at most 2m. A computable rational B_1 follows by the same product expansion, using (2m+1)^e≤3^e m^e. For the negative terms use upper envelopes including W_i; for the positive term use absolute errors on U_i,F_i. Every affected factor loses at least one power, so the total error degree is at most k−3. Widths zero do not occur at k>d. For m> B_1/g the kernel is strictly positive on the chosen box. If every normalized branch lies there, every intermediate t/m also lies there. Hence a nonbalanced split in this neighborhood has a strict improvement. The balanced split itself gives equality.

## 3. An effective neighborhood of the vertices

Let x be the largest part and y=n−x, and z=ceil(k/d). For 0<y≤x the simple subset bounds F_j(t)≤t^j show that the crossing sum is at most A x^z y^(k−z), with A the number of distinct width assignments. If a smaller width is assigned to x, shifting a power from y to x gives this bound since x≥y. By section 1 one can compute X ensuring U_k(x)≥(k a_k/2)x^(k−1) for x≥X, e.g. by comparing D_k 2^(k−2)/x with k a_k/2. Choose rational 0<θ≤1 with A θ^(k−z−1)≤k a_k/2, by halving; k−z−1>0. Then 0<y≤θx implies the crossing term is ≤y U_k(x). The unconditional superadditivity and increment inequality give a total score ≤F_k(n). The singleton has y=0 and gives a tie. In this region x≥n/d, so n≥d X suffices.

## 4. A certified gap on the remaining simplex and the cutoff

On the simplex normalized by n (write c_l=v_l/n now), define the polynomial

    D(c) = a_k(1−Σ c_l^k) − Σ_assign (∏ a_width) ∏ c_l^width_l .

Outside the box in section 2 and the vertex neighborhoods in section 3 the closed set to consider is

    Σc_l=1,  c_l≥0,  max_l |d c_l−1|≥ρ,  c_l≤1/(1+θ) for every l.

If empty the middle check is vacuous. Otherwise D is strictly positive everywhere on this compact set by the strict Muirhead/boundary argument in the R2 review. There is a simple rational method to produce its positive minimum *lower bound*, rather than relying on a nonconstructive choice of minimum. Subdivide [0,1]^d into closed dyadic boxes. Discard boxes certified disjoint by the displayed linear restrictions: split the maximum condition into 2d choices of one coordinate and sign, intersect the coordinate intervals with the resulting half spaces, and test if the sums of lower and upper endpoints bracket 1. This determines feasibility exactly. Evaluate D by rational interval arithmetic on each surviving box. Refine until the lower endpoints are all positive and return their minimum g_2; when all boxes were discarded skip this region. Termination follows because interval widths for a fixed polynomial tend uniformly to zero with box diameter and each surviving box meets the compact set.

Uniformly in all integer split sizes 0≤v_l≤n, the true difference F_k(n) minus the full score differs from n^k D(c) by at most B_2 n^(k−1). Compute B_2 from section 1 by the product expansion with v_l+1≤2n, adding the errors of the d within terms and the host itself. Thus n>B_2/g_2 bounds every split in the middle region. Return any integer strictly larger than d, d B_1/g, dX, and (if the region exists) B_2/g_2. If a split exceeds F_k(n), pick a maximizing split for that n. It can lie in neither the middle nor the vertex region, and a strict improvement in the center region contradicts maximality. This proves the algorithm's output claim.

For a bounded range of target columns combine the cutoff above with the universal star theorem and the balanced-child recurrence. If a sub-threshold counterexample is found the root tree assembled from its even children witnesses the failure. If no test fails, induction on host size applies to within terms and induction on target to the branch factors of crossing terms. Only the original internal arities 2 through d are needed; zero padding covers them all.

## E2/EFFECTIVE.md SHA256 00257a61342d1d7545a2e824b39afd0a122f8579431f4666e97c99fc479a7c77

# Effective finite decision for fixed degree and finitely many target widths

**Status.** Review candidate, derived by the E2 AI worker (30 November 2026), building on the coordinator's growth.md and eventual.md, the ternary width block and the owner's instruction to pursue reusable unrestricted reductions. Given integers d≥3 and K, there is a terminating algorithm deciding whether every even target of width ≤K is optimal in every admissible d-ary host of every size. A negative answer supplies a source-level host witness. This does not resolve universal quantification over d and K.

Proceed by width j up to K, stopping at a first failure. Use the known star and small-width theorems through 2d or their direct verification. Fix k>2d and suppose all smaller widths already certified. All constants below are rational. Define a_j by the even-on-even leading recurrence, a_0=a_1=1 and H_j=a_j(d^j−d), where H_j is the sum over distinct assignments of the products of child coefficients. Define L_i,w(i),D_i=i²−L_i as in coordinator/eventual.md. The clone/delete and blow-up/sampling bounds in BLOCK_THEOREM.md work for every already certified i. In particular F_i(t)≤a_i t^i and U_i(t)≤i a_i(t+1)^(i−1) on all t; for t≥i, F_i(t)≥a_i(t)_i and U_i(t)≥i a_i(t−i+1)^(i−1). The asymptotic source inducibility gives the same a_i (it is also the finite maximum limit under the smaller-width hypotheses).

## Effective curvature error

For 2≤j≤k and t≥0 we bound
$$
 W_j(t)\le a_j\{L_j(t+1)^{j-2}+B_j(t+1)^{j-3}\}.
$$
The product with B_j=0 is zero. Use B_0=B_1=B_2=0; W_0=W_1=0, W_2=1. For j=3 use B_3=(d−1)L_3. Off carry, the second root difference in two different slots is a sum of two-increment products. Each changed slot has capacity m=floor(t/d) and each other slot capacity m or m+1. By the upper estimates for smaller widths each oriented product is bounded by its child-density product times the two changed exponents times (m+1)^(j−2). If either exponent is zero this term vanishes. Averaging the two exponents gives exactly the coefficient a_j L_j d^(j−2), as in eventual.md. Thus
$$
 W_j(t)\le a_j L_j(t+d)^{j-2}.
$$
For j=3 in a carry W_3(dm+d−1)=W_3(m) because the target child widths are ≤1. This proves the base case. For r=j−2≥2 choose
$$
 B_j=\max\left((d-1)r d^{r-1}L_j,\quad\frac{(d^j-d)\,\operatorname{avg}_i B_{p_i}}{d^{r-1}-1}\right),
$$
where the average runs over the d target children. Off carry the first bound absorbs the difference between (t+d)^r and (t+1)^r by the mean value theorem. At a carry, let t=dm+d−1, so t+1=d(m+1). The exact W recurrence has inherited term W_j(m) and a sum over orientations of W_{p_i}(m) times the other F_{p_l}(m+1). Induction on target and host bounds the sum of the leading terms by
$$
 [a_j L_j+H_j\operatorname{avg}_i L_{p_i}](m+1)^r\le a_j L_j(t+1)^r,
$$
using the carry coefficient inequality of coordinator/eventual.md. The remainder is at most [a_j B_j+H_j avg_i B_{p_i}](m+1)^(r−1), absorbed by the second choice of B_j. For p_i=0,1 disregard their vanishing W. No host optimality for width k was needed.

## Quantitative root comparison

Write k=dp+b, p≥2 and R=(p+1)/(p−1/(d−1)). In a partition let x≥s be the largest and smallest parts. By coordinator/growth.md it suffices to consider s≥p and x<R(s+p), since wider comparisons either improve under transfer or are already dominated by F_k(total). Assume x≥s+2. The telescope comparing (x,s) to (x−1,s+1) has, for t=s,…,x−2, crossing summands
$$
 (U_i(t)U_j(s)-W_i(t)F_j(s))\prod_{l\ne1,2}F_{p_l}(m_l)
$$
summed over distinct oriented target assignments, minus the within-branch cost W_k(t). This follows from the exchange identity in eventual.md or BLOCK_THEOREM.md. Pair each assignment having i≠j with its swap. Set u=t/s≥1. Ignoring the effective lower order errors momentarily, the normalized coefficient for an equal pair z,z is u^(z−2)(z²u−L_z). For a mixed pair summed over the two orientations it is
$$
 u^{p-2}\big[p(p+1)(u^2+u)-L_{p+1}u-L_p\big].
$$
The inner terms increase for u≥1 since 3p(p+1)>(p+1)²≥L_{p+1}. Consequently they are bounded from below per orientation by
$$
 \delta=\min\{D_p,D_{p+1},(D_p+D_{p+1}-1)/2\}.
$$

We claim δ> k² R^(k−2)/d^k, which also bounds the leading parent cost (L_k/(d^k−d))R^(k−2). Indeed w(p)+w(p+1)≥1 and w(i)≤i, so for p≥3,
$$
 \delta\ge p(p-1)d^{-p}.
$$
Use R≤8/5=:T. The function k²(T/d)^k decreases for k≥dp≥9, because (1+1/k)^2 T/d<1. Using k=dp for an upper bound, the ratio of the putative cost to the displayed lower bound is at most
$$
 \frac{p}{p-1}d^{2-(d-1)p} T^{dp-2}
 \le \frac{27}{2T^2}\big[3(T/3)^3\big]^p<1.
$$
The last inequality already holds at p=3 and the power base is <1. For p=2, D_2=2 and D_3≥1 (for d=3 it equals 1, and otherwise w(3)≥1). Thus δ≥1. Now use R≤2, and k²(2/d)^k decreases for k≥2d≥6. At k=2d the cost is at most d²(2/d)^(2d)≤9(2/3)^6<1, since 2−2d<0 and d≥3.

For an explicit stopping test take any integer S>p+1. Define
$$
 \eta=(1-(p+1)/S)^{p+1},\quad
 E_z=L_z(1+1/S)^{z-2}+(B_z/S)(1+1/S)^{\max(0,z-3)}.
$$
Each U_z(v)≥z a_z v^(z−1)η and W_z(v)≤a_z E_z v^(z−2) for child z and v≥S; each remaining F_z(m_l)≥a_z s^z η. The parent envelope likewise uses E_k. Define c to be the minimum of z²η²−E_z for z=p,p+1 and [2p(p+1)η²−E_p−E_{p+1}]/2. Double S until both
$$
 3p(p+1)\eta^2>E_{p+1},\qquad
 c\eta^{d-2}>\frac{E_k}{d^k-d}[R(1+p/S)]^{k-2}
$$
hold. This terminates by the already proved strict limiting comparisons. Then throughout s≥S each symmetrized coefficient is positive and the middle factors may be bounded below. At every t the crossing gain is at least H_k c η^(d−2) s^(k−2), while t/s≤R(1+p/S) proves that the parent curvature is smaller. Thus all comparable partitions with s≥S admit a strictly improving transfer.

There are finitely many remaining near-comparable partitions: p≤s<S and x<R(S+p), all parts between these bounds. Enumerate their full balanced-child root scores directly against F_k(total). Any strict excess immediately constructs an original tree with even primary branches. If all pass, host induction and finite descent in sum of squares prove optimality for the column for all host sizes. A far partition that transfers into a passing near partition is covered, as is a large-s partition transferring one leaf. The recursion on target widths then decides the original question bounded by the input cap K, including unrestricted hosts.

The cutoffs may be enormous. No execution of this algorithm for unbounded K and no efficiency guarantee is claimed.

## coordinator/eventual.md SHA256 19be573d9e26bd9cfd924d08fb714921576e7cb6c5d9a676860bd784462296aa

# Every fixed column has only finitely many possibly bad balanced-child root comparisons

Coordinator derivation, 30 November 2026, building on the paper's asymptotic coefficient, branch C's finite-difference approach, and the universal superadditive-increment lemma. This is an all-arity reduction of the unrestricted problem. It gives no single finite check for all columns. Fix d≥3. We prove for each fixed k>d that, for all sufficiently large n, every padded partition of n with even children has score at most F_k(n). This conclusion about root scores is unconditional. An all-host conclusion for a fixed cap K additionally needs the smaller-host and smaller-column comparisons. A fixed-column threshold alone cannot exclude inheritance of a smaller host counterexample.

## 1. First and second differences of the balanced table

We obtain F_j(n)~a_j n^j with a_j>0 directly for the even hosts E_n; a_0=a_1=1. The paper’s Theorem 2.3 treats a distinct strictly d-ary sequence. For j≥2 divide the even root recurrence by n^j. Induction on the target gives one strictly positive limiting crossing term. The normalized counts are bounded by the subset bound, and the within-child terms have limiting coefficient sum d^(1−j)<1. Hence the upper and lower limits coincide (their difference is at most d^(1−j) times itself), and the limit is positive. At j=2 any nominal same-column zero-residue factor does not enter. For j≥2 write j=dp+b, take the d widths p_i equal to p or p+1 with sum j, multiplicity of distinct assignments m, and R=sum p_i². The root crossing constant at equal child scale is H=m∏a_{p_i}. The balanced recurrence gives H=a_j(d^j−d). Unused positions have width 0 and contribute 1. Set U=ΔF and W=Δ²F using forward differences.

We have U_j(n)~j a_j n^(j−1) for j≥1. Indeed F_j is discretely convex by the general increment lemma (and F_1 is linear); sandwich the increment between left and right secant slopes over intervals of length floor(εn), use F_j(n)~a_j n^j, then let ε↓0. U_0=W_0=W_1=0. Define
w(j)=b(d−b)/(d−1), L_j=(1−d^(1−j))(j²−w(j)) for j≥1, L_0=0.
Then limsup W_j(n)/(a_j n^(j−2))≤L_j for j≥2. For j=2, F_2=binom(n,2) gives L_2=2.

For j≥3 induct on j. Off a carry in the balanced child size (n mod d differs from d−1), the two successive unit increments may be realized in two distinct children of the same starting size. The second difference is the discrete mixed difference at those two children; the within terms cancel. Each crossing monomial differentiates its two corresponding factors once, leaving all others unchanged. On normalization by a_j n^(j−2), the asymptotic coefficient equals
(1−d^(1−j)) d(j²−R)/(d−1) = L_j.
Indeed averaging the ordered distinct slot indices gives sum_{i≠l}p_i p_l/[d(d−1)], and the child scale contributes (d^j−d)/d^(j−2). Every one of the finitely many off-carry residues has this limit, including vanishing derivative factors for unoccupied slots.

At n=dm+d−1 (carry), one can realize both increments in the same child of initial size m, with the other d−1 children all of size m+1. The exact second difference is W_j(m) plus the sum of crossing monomials with W_{p_i}(m) in the changed slot. On the original normalization the inherited W_j has limiting scale d^(2−j), and the sum has limsup ≤(1−d^(1−j))d sum_i L_{p_i}. These bounds give a finite global limsup: along carry indices the normalized quantity is bounded by a contraction times the smaller-host quantity plus a uniformly bounded term; off-carry indices are already bounded. Consequently it is enough to check
(1−d^(1−j)) d sum L_{p_i} ≤ (1−d^(2−j)) L_j.
For 3≤j≤d every child width is ≤1. For j>d the following stronger bookkeeping also supplies the strict margin used below.

Let D_i=i²−L_i=w(i)+d^(1−i)(i²−w(i)), with D_0=w(0)=0. Then
sum_i D_{p_i} > w(j)+d^(1−j)(j²−w(j)).
In fact sum w(p_i)≥w(j). If p≡0 modulo d, the sum is b; if p≡−1 modulo d it is d−b; otherwise every summand is ≥1. Each bound dominates b(d−b)/(d−1), including the endpoints. At least one positive child width z=ceil(j/d) is ≥2, and z²−w(z)≥z²−z≥2. Also 2d^(j−z)>j² for d≥3, j≥4: it suffices that 2·3^floor(2j/3)>j², checked at j=4,5,6 and propagated in steps of three (factor 9). This proves the strict bookkeeping bound. Using (j²−R)/(d−1)=R−w(j)=(j²−w(j))/d gives the preceding carry inequality and also
M=(j²−R)/[d(d−1)]−(sum_i L_{p_i})/d−L_j/(d^j−d)>0.
Thus the leading curvature margin is strictly positive at every fixed target j>d. The constants depend on j and d and can become very small.

## 2. Every near-centered split can eventually be balanced

Consider k=j>d and a sequence of noncentered partitions with n→∞ and each child size asymptotic to m=n/d. Call the largest x, smallest s, so x−s≥2. Hold the other d−2 capacities fixed. The crossing score P can be written V(x)^T K V(s), where V=(F_p,F_{p+1}) and the symmetric 2×2 matrix K consists of nonnegative allocation counts from the other slots. For b=0 retain just F_p. Moving from (x,s) to (x−1,s+1) changes the full root score by the sum over t=s,...,x−2 of
(ΔV(t))^T K ΔV(s) − (Δ²V(t))^T K V(s) − W_k(t).
This exact identity follows by telescoping V(x−1)−V(s) and ΔV(x−1)−ΔV(s); the final term is the loss inside the two children. All relevant t/m→1 uniformly. The lower limit of every summand divided by H m^(k−2) is at least M>0. For the first term the limiting coefficient is the mean of p_i p_l for two distinct ordered child positions, i.e. (k²−R)/[d(d−1)]. For the second term the upper bound averages L_{p_i} over the one distinguished slot. For the last term it is L_k a_k/H. These estimates apply uniformly along the sequence (equivalently choose a worst t from each finite interval). Hence all sufficiently large such splits admit a strictly improving transfer. This step uses actual even-host counts with all within-child terms included.

## 3. The other possible limiting root profiles

At total size n choose a split maximizing the balanced-child score; among maximizers choose the smallest sum of squared sizes. Include the formal singleton split of score F_k(n) if useful, or consider only splits with strict excess. Suppose there are strict-excess splits for unbounded n. Pass to a subsequence of such maximizing partitions with normalized positive/zero coordinates converging to x_i, sum 1.

A profile that is neither uniform nor a simplex vertex has a strict leading loss. This is the strict form of the source's Muirhead argument: group the mixed monomials of (sum x_i)^k−sum x_i^k by exponent partition. Their normalized symmetric means dominate the normalized symmetric mean of the balanced exponents p_i. The positive coefficient and normalization are fixed by equality at the uniform vector. In the positive interior, at least the partition (k−1,1,0,...,0) strictly majorizes the balanced partition and has strictly greater symmetric mean when the coordinates are not all equal. This strictness is the strict AM–GM step in Muirhead, valid for positive nonconstant coordinates and distinct comparable exponent partitions. On a boundary with at least two positive and at least one zero, the balanced product vanishes since k>d, while the mixed sum is positive. Asymptotics extend to zero coordinates by F_i(t)=O((1+t)^i) for i>0. Thus neither case can have asymptotic score ≥a_k n^k.

Near a vertex write x for the largest integer part and y=n−x=o(x). For y>0 the crossing term is at most C x^z y^(k−z), z=ceil(k/d), from the elementary subset bounds on each branch, summing finitely many assignments (if a smaller exponent falls at x, use y≤x). Since k−z>1, this is o(y U_k(x)). The other branch scores total at most F_k(y) by superadditivity. The proved increment inequality now bounds the whole score by F_k(x+y) for all sufficiently large such n. At a balanced limit Section 2 gives a strictly improving transfer, contradicting maximality. This contradiction proves the assertion.

## What this leaves

For any fixed d,K there are only finitely many possible first-failure balanced-child root tests among targets ≤K. This argument as written supplies no numerical host cutoff; existential finiteness must not be reported as a completed finite decision algorithm or as an all-host proof for an unchecked column. An explicit quantitative version would bound the secant, carry, coefficient and compact-profile errors, then check the remaining finite region. A general resolution needs either effective uniform descent in k,d or an independent global comparison.

## coordinator/growth.md SHA256 f9c0830bc5b3ba07582725ae493c6a2b3673d28625ab5e882ec9d07863f054f5

# Increment superadditivity, witness lifting and a restriction on least failures

Derivation by the coordinating AI, extending branch C's aligned-sibling argument. Convexity was independently derived by branch A. The original task and reduction hypothesis were supplied by Dhruv. The lemma below is unconditional unless a smaller-target hypothesis is explicitly stated.

Fix d≥3. Write F_j(n) for the even-on-even count; F_0(n)=1 including n=0, F_j(0)=0 for j>0. Let U_j(n)=F_j(n+1)−F_j(n). For every j≥2, U_j is nonnegative, nondecreasing and superadditive. Hence F_j(x+y)≥F_j(x)+F_j(y)+y U_j(x).

For 2≤j≤d this is proved in C/star-proof.md when j≥3; for j=2 use U_2(n)=n. Also F_1(n)=n is superadditive and U_1=1 is nondecreasing. Induct on j>d. Write j=dp+b, 0≤b<d, and Q(i)=F_p(i)+z F_{p+1}(i). Its coefficients are nonnegative, nondecreasing and superadditive by the smaller-column results (including p=1). Those results also make ΔQ nonnegative and nondecreasing coefficientwise. For n=dm+r, let H(n) consist of r copies of m+1 and d−1−r copies of m. Direct root counting gives
U_j(n)=U_j(m)+[z^b] ΔQ(m) ∏_{v∈H(n)}Q(v).
At n=0, U_j(0)=0 separately. The coefficient term is nonnegative and nondecreasing: both the sorted sibling vector and floor(n/d) increase coordinatewise. This yields nonnegativity and monotonicity of U_j by induction on n, using the smaller host for the difference at a carry.

For a+b=N (here b is an addend, independent of the residue parameter above), align the high entries of H(a),H(b) disjointly if their residue sum is ≤d−1 and with full union otherwise. H(N) is their sum, with one overlap entry reduced by one in the latter case. At that entry Q of the new value dominates both old Q's, since each original argument was positive. At every other coordinate Q of the sum dominates the sum of the old Q's. There is at least one other coordinate because d≥3. Expansion of the products of nonnegative polynomials thus bounds the sum of the two original products, coefficientwise, even after the one decrement. ΔQ at floor(N/d) dominates its value at each original quotient. The quotient U_j term is superadditive by induction on N and monotone across a carry. This proves superadditivity of U_j. Telescoping U_j(x+t)−U_j(t)≥U_j(x) for 0≤t<y proves the asserted double increment. This argument has no optimality assumption.

For k=dj the centered host at n=dm and the root perturbation (m−1,m+1,m,...,m) of even children have score difference (perturbed minus centered)
Δ²F_{dj}(m−1)+F_j(m)^(d−2) [F_j(m−1)F_j(m+1)−F_j(m)^2].
The identity is from the recurrence and Δ²F_{dj}≥0. Thus any strictly log-convex supported cell gives an original counterexample. Even a weakly log-concave cell must have enough slack to pay for the within-child second difference. Branch A independently derived the displayed lifting identity after the coordinator proposed this experiment.

Conditional concentration lemma. Take k=dp+b>d with p≥2, let i_max=p if b=0 and p+1 otherwise. Assume the conjecture for smaller target sizes at ALL host sizes. For a full root score with even children write largest size x, smallest s and y=n−x. A vector with s<p has zero crossing term and incurs at most F_k(n) by superadditivity. Otherwise s≥p. If
x≥ i_max (s+p)/(p−1/(d−1)),
then either transferring a leaf from x to s does not lower the total score, or the vector already has score at most F_k(n).

Indeed, for any assigned target size h in {p,p+1} at s, cloning one host leaf (always legal in the bounded-degree class) and using smaller-target extremality gives F_h(s+1)≥(1+h/s)F_h(s). Deleting one position and averaging gives F_i(x−1)≥(1−i/x)F_i(x) for the size i at x. Both are direct double counts and remain valid on zero support. For each original positive crossing allocation, keep its assignment to the same branches after transfer. Its gain divided by its old score is at least (h−i(s+h)/x)/s ≥ [p−i_max(s+p)/x]/s ≥1/((d−1)s)≥1/y; here x≥i_max makes the bound increasing in h. Terms formerly zero cannot detract. Hence crossing gain ≥P/y for old crossing score P. If the total score drops, this gain is less than the lost within-child increment U_k(x−1)−U_k(s)≤U_k(x). Thus P≤yU_k(x), and the whole score is at most F_k(x)+F_k(y)+yU_k(x)≤F_k(n). Vectors with zeros or a single positive part require no balancing. Therefore at the least failing target and least failing host size, initial optimization of children followed by repeated permitted transfers (decreasing sum of squares) would produce a failing full root whose sizes violate the displayed large-imbalance condition. It remains necessary to treat comparable but noncentered root sizes. This statement does not prove optimality for every prescribed highly unbalanced partition unless the transfer chain is also controlled.

## B2/strong.md SHA256 a6639d286a0a8a4897a5def76b8d222072a3df02fbd180f472d18848f0c360b8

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

## B/reduction.md SHA256 6c2bf4edbe22d01c2497085df7aa841fc0deba6774922a3fd93d42baae654c2f

# B. Exact root criterion, all arities

Fix d ≥ 2. Write P_j=E_j^d and F_j(x)=c(P_j,E_x^d) for x>0; put F_j(0)=0 for j>0 and F_0(x)=1 including x=0 (an omitted branch). For j≥2 pad the multiset of positive leaf sizes of children of P_j by zeros to length d and call it M_j. For a host root with child subtrees T_1,…,T_m (2≤m≤d), pad with formal empty slots. For positive i let u_i(T)=c(P_i,T); u_0(T)=1; u_i(empty)=0 for i>0. Then

u_j(T)=Σ_l u_j(T_l)+Σ_{a distinct permutations of M_j} Π_l u_{a_l}(T_l).

Indeed, each successful subset is either internal to one branch, or meets at least two branches and induces the target root at the host root. For a crossing subset its occupied slots and the sizes of all restrictions determine exactly one permutation. Conversely an allowed permutation and an independent choice of one matching subset per occupied child determine a unique subset. For even targets, equal child sizes imply identical requested shapes, so no multiplicity correction beyond distinct arrangements is needed. Padding empty slots creates no extra choices. The one-leaf target instead has exactly as many copies as there are leaves.

For integer x_l≥0 with 2≤#{l:x_l>0}≤d, n=Σ_l x_l, let S_j(x) be the RHS above with counts F_i(x_l). The original conjecture is equivalent to S_j(x)≤F_j(n) for all these x and 2≤j≤n. Necessity uses the explicit join of even branches. For sufficiency use strong induction on host size simultaneously for every target. Every occupied child is strictly smaller than n. The recurrence is monotone in all nonnegative child counts. Larger-than-host targets contribute zero. Thus the child bounds and the partition inequality imply extremality at n. A negative partition inequality immediately yields an original counterexample; a negative intermediate exchange only refutes that exchange argument.

A related unconditional exact witness reduction: choose a smallest host size for which any target is counterexample; replacing all children by even trees preserves or increases the offending score. Distinct permutations permit computation by coefficient extraction with products of polynomials in up to two marker variables (one for each positive target child size).

Scope: rigorously derived structural equivalence, still requires proving the partition inequality or finding a violation. Dhruv proposed this reduction in the task; Worker B supplies its proof and boundary treatment.
