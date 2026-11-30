# Strict adjacent-column comparison at every perfect width and bounded arity d≥3

**Review candidate.** Let F_j(n) count E_j in E_n at fixed d≥3. Conditional on the perfect-width extremality theorem of S2 (and the reviewed small targets 3,4 in the ternary base), for every q=d^e, e≥0, and n≥q,
$$
 R_q(n+1)-R_q(n)\ge 1/16,\qquad R_q(n)=F_{q+1}(n)/F_q(n).
$$
In particular all adjacent host minors for the neighboring perfect and perfect-plus-one columns have the TP2 sign. The finite-extremality assertion for the perfect-plus-one targets is not among the hypotheses or conclusions. This result was derived by E3 using the perfect-column recurrence, the source target shapes, the owner's instruction to seek general target-size induction, and the less-than-two-copies-per-extra-leaf count below.

If h is perfect, E_{h+1} is obtained from E_h by replacing one leaf with a binary cherry. Either leaf of that cherry may be deleted to recover E_h. Hence, by counting each such expansion of an h-subset with one extra leaf,
$$
 0\le F_{h+1}(u)\le (u-h)F_h(u)/2\quad(u\ge h).
$$
For h≥d the two leaves are the only possibilities: deleting elsewhere leaves the binary cherry, whereas a perfect tree has only internal degree d. At h=1 the same bound holds with equality. Only the two guaranteed deletions are needed.

In a balanced (n+1)-host distinguish the branch that grew from m to m+1, m=floor(n/d), when a distinguished leaf was added. Let h=dq and n≥h, so m≥q, and write the n-host capacities m_i=m or m+1. The root recurrences take the form
$$
 F_h=A+B,\quad F_{h+1}=C+B S,\qquad
 A=\sum F_h(m_i),\quad C=\sum F_{h+1}(m_i),\quad
 B=\prod F_q(m_i),\quad S=\sum R_q(m_i).
$$
Put R=R_h(n), and denote values at n+1 by primes. Exact subtraction gives
$$
 (A'+B')\Delta R_h
 =\Delta F_{h+1}(m)-R\,\Delta F_h(m)
   +\Delta B(S-R)+B'\Delta R_q(m).
$$
Multiplicities in the crossing term are the d positions of the single larger pattern. If m+1<h, all within components vanish at both n and n+1, giving ΔR_h=ΔR_q(m).

Otherwise m+1≥h. The perfect column maximum and the even-host leading constants give the standard bounds F_h(u)≤a_h u^h and F_q(m)≥a_q(m)_q. The perfect-child leading recurrence is a_h=a_q^d/(d^h−d). Therefore
$$
  F_h(m+1)/F_q(m)^d\le
 \epsilon_q:=\frac{(d/(d-1))^{dq}}{d^{dq}-d},
$$
since (m+1)/(m−q+1)≤d/(d−1). This also applies to q=1 with F_1(m)=m. Both B,B' are ≥F_q(m)^d, and A,A'≤d F_h(m+1).

We have R≤n/2≤d(m+1)/2 by the expansion bound. By deletion at h, ΔF_h(m)≤h F_h(m+1)/(m+1), so the negative term RΔF_h(m) costs at most dh ε_q B'/2. Next, R−S=(C−A S)/(A+B)≤C/(A+B)≤(m+1)d ε_q/2. Deletion at q gives ΔB/B'=ΔF_q(m)/F_q(m+1)≤q/(m+1). Thus ΔB(S−R) costs at most dq ε_q B'/2. The first term ΔF_{h+1}(m) is nonnegative even without optimality at h+1, by nesting the balanced hosts. If ΔR_q≥l_q throughout its support, this proves
$$
 \Delta R_h\ge\frac{l_q-d(d+1)q\epsilon_q/2}{1+d\epsilon_q}
 \ge l_q-\frac{d(d+1)q+d}{2}\epsilon_q
$$
as long as l_q≤1/2 and the numerator is nonnegative. The estimates below ensure that condition successively at every level.

For d≥4 use l_1=1/2 from R_1(n)=(n−1)/2. We have ε_q≤2(d−1)^(−dq). Hence the total loss even summed across all positive integer q is at most
$$
 d(d+2)\frac{x}{(1-x)^2},\qquad x=(d-1)^{-d}.
$$
Here x≤1/81 and d(d+2)x≤d(d+2)/3^d≤24/81 by successive ratios at d≥4. The loss is <1/3. This even gives a lower slope >1/6 for these degrees.

At d=3 start at q=3 with l_3=1/8; q=1 is already known. For n≥20, cloning width 4 and deleting width 3 give
$$
 \Delta R_3\ge R_3(n)\frac{n-8}{n(n+1)}
 \ge\frac6{13}(1-3/n)^4\frac{n-8}{n+1}
 \ge\frac6{13}(17/20)^4\frac{12}{21}>1/8.
$$
The middle inequality uses the falling-factorial lower bound at width 4 and power upper bound at width 3, with a_4/a_3=6/13. For n=3,…,19 the exact balanced recurrence in tpbase.py gives least slope 36/104, at n=6, and all seventeen numerators of the test against 1/8 are nonnegative. The first loss, q=3, is below (39/2)/500 since ε_3<1/500. All later powers are ≥9 and have ε_q≤2/8^q, so the remaining loss is ≤15 Σ_{q≥9} q/8^q <1/1000. The total loss is below 1/16. Together these bounds establish the claim in all degrees.
