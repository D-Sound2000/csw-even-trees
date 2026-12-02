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
