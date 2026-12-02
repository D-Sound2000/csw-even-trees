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
