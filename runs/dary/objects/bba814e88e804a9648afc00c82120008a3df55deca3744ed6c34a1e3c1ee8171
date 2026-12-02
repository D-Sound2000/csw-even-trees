
## File C2/ternary-seven.md

# The seven-leaf even ternary tree is extremal at each host size

**Theorem.** For every $n\ge7$ and every rooted, unordered ternary tree with $n$ leaves and all internal degrees two or three, the number of induced copies of $E^3_7$ is at most $c(E^3_7,E^3_n)$.

**Credit.** The source conjecture is due to Dossou-Olory and Wagner. Dhruv Soundarapandian authorized and directed this all-arity investigation. Branch C2 derived the seven-leaf estimates and finite certificate on 2026-11-30, using its earlier three-star theorem and the coordinator's growth and concentration lemmas.

### Root score and ranges

Write $A(n)=\binom n2$, $B(n)=c(E^3_3,E^3_n)$, and $H(n)=c(E^3_7,E^3_n)$, with value zero at zero. Write $\Delta g(n)=g(n+1)-g(n)$. Set $u=\Delta B$ and $w=\Delta^2 B$. For every triple of branch sizes $a,b,c$, the even-branch root score is
$$
 \sum_{i\in\{a,b,c\}}H(i)+B(a)A(b)A(c)+A(a)B(b)A(c)+A(a)A(b)B(c),
 \tag{1}
$$
where the sum is over the three positions with multiplicity. This is because the target root has branches of sizes $2,2,3$, the last a star. For arbitrary branches their pair counts are exactly $A(i)$ and their star counts are at most $B(i)$ by the all-star theorem. Thus induction on host size reduces the theorem to showing (1) at most $H(a+b+c)$ for every tuple.

Sort the three parts as $s\le m\le x$. Balanced tuples attain equality. If $s<2$, all crossing products vanish and superadditivity of $H$ settles (1). Otherwise $x\ge s+2$ is the only case to address; set $\delta=x-s-1$. The concentration lemma in ../coordinator/growth.md applies with $d=3,p=2,i_{\max}=3$, since the smaller targets 1 through 6 have already been proved extremal by ../C/star-proof.md and ../C/one-or-two-proof.md. Its threshold is $x\ge2(s+2)$. Under this condition, either transfer from $x$ to $s$ is nondecreasing for (1), or the present score is already at most $H(a+b+c)$. Thus it suffices to show a nondecreasing transfer for
$$
 s+2\le x\le 2s+3,\qquad s\le m\le x. \tag{2}
$$
At each accepted transfer the sum of squares decreases, so the resulting chain is finite.

### Bounds for the three-star count

By ../C/star3-proof.md specialized to $d=3$,
$$
 s(s-1)/8\le u(s),\quad 0\le w(s)\le(s+2)/3,\quad B(s)\le(s^3-s)/24.
 \tag{3}
$$
Summing the lower bound for $u$ gives $B(s)\ge s(s-1)(s-2)/24$. Also $u(s)\le s(s+2)/8$. To verify this last estimate, substitute the bound for $u(q)$ in $u(3q+r)=u(q)+q^2+qr+\binom r2$. The claimed upper numerator minus the resulting numerator, after multiplying by eight, is $(4-2r)q+3r(2-r)\ge0$.

### Transfer in the crossing part

The change from transferring one leaf from $x$ to $s$ in the crossing terms in (1) is
$$
 \delta B(m)s(x-1)/2 + A(m)G,
$$
where
$$
 G=A(x-1)u(s)-(x-1)B(s)+sB(x-1)-u(x-1)A(s).
$$
These identities follow by expanding the three products, including $A(x-1)A(s+1)-A(x)A(s)=\delta s(x-1)/2$. With an overbar denoting the average over integers $t=s,\ldots,x-2$, the mixed term satisfies
$$
 G/\delta=\tfrac{x+s-2}{2}u(s)-A(s)\overline{w(t)}+s\overline{u(t)}-B(s).
$$
Indeed the relevant telescoping sums have exactly $\delta$ terms. Bound the first, second and fourth terms by (3) and apply $\overline{u(t)}\ge\overline{t(t-1)}/8$. Since $\overline{t}=(x+s-2)/2$ and $t=s+i$ for $i=0,\ldots,\delta-1$, this yields
$$
 G/\delta\ge \frac{s}{48}
 [\,2s^2-25s+21+(5s-5)\delta+2\delta^2\,].
 \tag{4}
$$
For $\delta\ge1$ and $s\ge9$ the bracket is at least its value $2(s-1)(s-9)$ at $\delta=1$. Hence the crossing gain per transferred-unit factor $\delta$ is at least
$$
 B(m)s(x-1)/2\ge s^2(s-1)(s-2)(x-1)/48. \tag{5}
$$

### Paying for the within-branch loss

For $t\ge0$, set $a=\lceil t/3\rceil$. Then
$$
 \Delta^2 H(t)\le (a+1)^5/6. \tag{6}
$$
To prove this, put $t=3q+r$ and let $L(i)=A(i)+zB(i)$. The root-spanning term is $[z]\prod_i L(i)$. If $r<2$, successive even-host increments enter different smallest branches, and direct differencing gives
$$
 \Delta^2 H(t)=q^2 B(v)+2q u(q)A(v), \qquad v=q+r\le a .
$$
Using (3), the upper bound on $u$, and $q,v\le a$ gives $q^2 B(v)\le(a+1)^5/24$ and $2q u(q) A(v)\le(a+1)^5/8$. In the latter term use $u(q)\le(q+1)^2/8$ and $A(v)\le v^2/2$.

At $r=2$ the sibling sizes stay $a=q+1$ across the carry. The next increment changes the same branch. Since $\Delta^2 L(q)=1+zw(q)$,
$$
 \Delta^2 H(t)=\Delta^2 H(q)+2A(a)B(a)+w(q)A(a)^2.
$$
The last two terms together are at most $a^5/24+(a+1)a^4/12\le(a+1)^5/8$. For the induction term, if $a\ge2$, $\lceil (a-1)/3\rceil+1\le3(a+1)/4$; this follows from $\lceil(a-1)/3\rceil\le(a+1)/3$ for $a\ge2$. Since $(3/4)^5<1/4$, induction bounds the first term by $(a+1)^5/24$. At $a=1$ both sides of the claimed estimate can be checked directly from $H(0)=H(1)=H(2)=H(3)=H(4)=0$. This proves (6).

For $s\le t\le x-2$ we have $\lceil t/3\rceil+1\le(x+3)/3$. The within-branch loss upon transfer is $\Delta H(x-1)-\Delta H(s)=\sum_{t=s}^{x-2}\Delta^2 H(t)$, so its per-$\delta$ upper bound is $(x+3)^5/1458$. Now if $s\ge30$ and (2) holds, $x+3\le 11x/10$ and $x+3\le11s/5$. Consequently
$$
 \frac{(x+3)^5}{1458}
 \le\frac{(11/10)(11/5)^4}{1458}\,xs^4
 <\frac{xs^4}{56}
 <\frac{s^2(s-1)(s-2)(x-1)}{48}.
$$
For the last inequality use $(1-1/30)^2(1-2/30)>6/7$ and $x\ge s$. Equation (5) pays the loss.

### Remaining finite comparisons

When $2\le s\le29$ there are 490 pairs $s+2\le x\le 2s+3$ and 6,426 triples with $s\le m\le x$. The self-contained integer calculation in finite.py evaluates $A,B,H$ from their exact balanced recurrences through $x+1\le62$. For each triple it expands the preceding crossing and within-branch changes and compares the resulting integer to zero. The least net gain was 4, with no negative result. The input and output are finite-input.json and finite-output.json. Its finite loops can be checked directly, or reproduced using the bounded runner in the repository. Thus all transfers in (2) are nondecreasing, completing the required vector induction and the all-host theorem.

## File C2/ternary-eight-nine.md

# The eight- and nine-leaf even ternary targets

**Theorem.** For $k=8$ or $9$, every $n\ge k$ and every admissible $n$-leaf ternary host, the even host attains the maximum number of copies of $E_k^3$.

**Credit.** Branch C2 derived these extension estimates and the finite certificates in response to the coordinator's request on 2026-11-30, using the same three-star estimates and conditional concentration lemma as in ternary-seven.md. Dhruv Soundarapandian selected the problem and directed the research. The original conjecture is due to Dossou-Olory and Wagner.

Use the notation $A,B,u,w,s,m,x,\delta,G$ from ternary-seven.md. In particular $A(j)=\binom j2$, $B(j)$ is the balanced-host count for the ternary three-star, and $u=\Delta B$, $w=\Delta^2B$. Write $H_j(n)=c(E^3_j,E^3_n)$ and $W_j=\Delta^2 H_j$. For the eight-leaf target the crossing term consists of the three placements of branch sizes $(2,3,3)$. For nine leaves the crossing term is a single product of three three-star counts. The three-star theorem and induction again reduce every host to the score for even branches of given sizes.

Treat $k=8$ first, then $k=9$, so the smaller-target hypotheses of ../coordinator/growth.md have been established, using ternary-seven.md at $k=7$. At $k=8$ the concentration threshold is $2(s+2)$, and at $k=9$ it is $3(s+3)/(3-1/2)\le 2(s+2)$. Any branch size below the minimum target branch size gives zero crossing term. Thus a sufficient inward-transfer claim is the same as before:
$$
  s\ge2,\quad s+2\le x\le2s+3,\quad s\le m\le x. \tag{1}
$$
The target count in the smaller branch can vanish for some of the included cases; including them is harmless.

### Two transfer gains

Put $J=B(x-1)u(s)-u(x-1)B(s)$, the change in $B(x)B(s)$ from the transfer. Expanding the crossing terms gives gains
$$
 B(m)G+A(m)J\quad(k=8),\qquad B(m)J\quad(k=9).
$$
With bars denoting averages over $s,\ldots,x-2$ and $\mu=(x+s-2)/2$ their mean, we have
$$
 \frac{J}{\delta}=u(s)\overline{u(t)}-B(s)\overline{w(t)}
 \ge \frac{s(s-1)}{576}
   [9\mu(\mu-1)-8(s+1)(\mu+2)].
$$
This uses the three-star estimates $u(s)\ge s(s-1)/8$, $B(s)\le(s^3-s)/24$, $w(t)\le(t+2)/3$, and $\overline{t(t-1)}\ge\mu(\mu-1)$. The bracket is increasing for $\mu\ge s\ge2$ (its derivative is $18\mu-8s-17>0$). Substitution $\mu=s$ gives $s^2-33s-16$.

Suppose henceforth $s\ge200$. Then
$$
 \frac{J}{\delta}\ge \frac{s^4}{700},\qquad
 \frac{G}{\delta}\ge \frac{s^3}{26},\qquad
 B(m)\ge \frac{s^3}{25},\qquad A(m)\ge \frac{s^2}{3}.
 \tag{2}
$$
For the first inequality, $(199/200)(1-33/200-16/200^2)/576>1/700$. For the second, equation (4) of ternary-seven.md gives $G/\delta\ge s(s-1)(s-9)/24$, and $(199/200)(191/200)/24>1/26$. The third follows from $B(s)\ge s(s-1)(s-2)/24$. All four lower bounds increase with $s$ after normalization by the indicated powers. Therefore the crossing gains divided by $\delta$ are at least
$$
  (1/650+1/2100)s^6\quad(k=8),
  \qquad s^7/17500\quad(k=9).
 \tag{3}
$$

### Upper bounds for loss

With $a=\lceil t/3\rceil$, for every $t\ge0$,
$$
 W_8(t)\le \frac7{384}(a+1)^6,\qquad
 W_9(t)\le \frac1{1536}(a+1)^7.
 \tag{4}
$$
For $t=3q+r$ with $r=0,1$, consecutive leaf increments are in two distinct smallest branches. If $L(j)=A(j)+zB(j)$, the root contribution to $W_8$ or $W_9$ is the degree two or three coefficient of $(q+u(q)z)^2L(q+r)$. These are
$$
 u(q)^2 A(q+r)+2q u(q)B(q+r),\qquad u(q)^2 B(q+r)
$$
respectively. The inequalities $u(q)\le(q+1)^2/8$, $A(v)\le v^2/2$, $B(v)\le v^3/24$, and $q,q+r\le a$, give (4) since $1/128+1/96=7/384$.

At $r=2$ the changed child can be the same for both increments and $a=q+1$. The root contribution to the second difference is the relevant coefficient of $(1+w(q)z)L(a)^2$. Thus
$$
 W_8(t)=W_8(q)+B(a)^2+2w(q)A(a)B(a),\qquad
 W_9(t)=W_9(q)+w(q)B(a)^2.
$$
Using $w(q)\le(a+1)/3$, the root contributions are at most $(a+1)^6/64$ and $(a+1)^7/1728$, respectively. For $a\ge2$, the argument in the inductive bound obeys $\lceil q/3\rceil+1\le 2(a+1)/3$, from $\lceil(a-1)/3\rceil\le(a+1)/3$. Since $(2/3)^6<1/7$ and $(2/3)^7<1/9$, the recursive terms occupy at most $1/7$ and $1/9$ of the respective right sides of (4). The root bounds occupy the complementary fractions $6/7$ and $8/9$. At $a=1$ both second differences vanish directly. This proves (4).

For a transfer satisfying (1), every $s\le t\le x-2$ has $\lceil t/3\rceil+1\le(x+3)/3\le(2s+6)/3\le(17/25)s$ when $s\ge200$. It follows by exact rational comparison that
$$
  \tfrac7{384}(17/25)^6<1/500<1/650+1/2100,\qquad
  \tfrac1{1536}(17/25)^7<1/17500.
$$
The within-branch loss is the sum of $W_k(t)$ over $\delta$ such indices $t$. Hence (3) pays this loss for each target.

### Finite remainder

For $2\le s\le199$, family.py tabulates $B,H_8,H_9$ from the exact root recurrence up to the maximum branch argument. For each $s+2\le x\le2s+3$, it first checks $G,J\ge0$ and then compares the two exact net gains at $m=s$ to zero. Since $A(m),B(m)$ are nondecreasing, this suffices for every integer $m$ in the required interval. The eight disjoint input ranges and their outputs are family-{input,output}-*.json. All comparisons passed. The least eight-leaf gain is 1 and the least nine-leaf gain is 0.

As in ternary-seven.md, every smooth transfer decreases the sum of squares and the far alternative already bounds the current score. Thus each root vector is bounded by its even-host score. Induction on arbitrary hosts, including roots with two children, proves both statements.

## File coordinator/eventual.md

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

## File coordinator/growth.md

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

## File C/star-proof.md

# Finite extremality of every star target

**Theorem.** Fix integers $d\ge k\ge3$. For every $n\ge k$, the even $d$-ary tree $E_n^d$ maximizes the number of induced $k$-leaf stars among all $n$-leaf rooted trees with internal arities in $\{2,\ldots,d\}$. For $k=1,2$ every host has the same count. These statements establish Conjecture 1.1 when $k\le d$.

**Provenance.** Branch C derived this argument on 2026-11-30. The target and basic recurrence are from Dossou-Olory and Wagner, Conjecture 1.1 and Lemma 2.1. This argument generalized a previous direct cubic estimate in the same branch. No claim of literature priority is made.

Let $e_j(v)$ be the $j$th elementary symmetric polynomial in the entries of $v$. Set $f(n)=c(E_k^d,E_n^d)$ and $f(0)=0$. For any vector $v$ of $d$ nonnegative integer branch sizes, put $F(v)=\sum_i f(v_i)+e_k(v)$. This counts stars in a host with even branches of those sizes. A star sits inside one branch or has one leaf in each of $k$ distinct branches. For balanced $v$ of total $n$, $F(v)=f(n)$, including the one-leaf case. Trailing zeros represent absent branches.

### Growth of the even-host count

Put $u(n)=f(n+1)-f(n)$ and $w(n)=u(n+1)-u(n)$. For $n=dq+r$, $0\le r<d$, let $A(n)$ be a vector with $d-1$ entries, $r$ of size $q+1$ and the others of size $q$. Comparing consecutive balanced splits by enlarging one smallest part gives
$$
 u(n)=u(q)+e_{k-1}(A(n)).
 \tag{1}
$$
For $r<d-1$, take consecutive increments in different smallest parts. The single changed entry of $A(n)$ gives $w(n)=e_{k-2}(B)$ where $B$ has $d-2$ entries, $r$ equal to $q+1$ and the remainder equal to $q$. For $r=d-1$ the two sibling vectors in (1) coincide, giving $w(n)=w(q)$. Hence
$$
 0\le w(n)\le \binom{d-2}{k-2}\lceil n/d\rceil^{k-2}.
 \tag{2}
$$
This follows directly off a carry and by induction on a carry, with $w(0)=0$. In particular $u$ is nonnegative and nondecreasing.

The stronger assertion $u(a+b)\ge u(a)+u(b)$ holds for all $a,b\ge0$. Induct on $a+b$, the zero cases being immediate. If the residues modulo $d$ sum to at most $d-1$, arrange the larger entries of $A(a)$ and $A(b)$ in disjoint positions. Their coordinatewise sum is $A(a+b)$ up to permutation. Every monomial in $e_{k-1}$ is superadditive under addition of nonnegative vectors, by expanding its product. In the carry case, write the residues as $r_a,r_b$ and arrange their larger entries with union of all $d-1$ positions. Exactly $r_a+r_b-(d-1)>0$ positions overlap. From one overlapping position $j$ subtract one after adding the vectors. This produces $A(a+b)$, since exactly $r_a+r_b-d$ positions remain at the larger size. The modified entry is at least both original entries as both are positive. For a monomial containing $j$, the product over the other $k-2\ge1$ entries of their sums is at least the sum of the corresponding two products. Multiplying by the modified entry therefore bounds the two original full products in sum. Monomials excluding $j$ satisfy the ordinary expansion bound. This proves superadditivity of the second term of (1). For the first term use induction on the two quotients and monotonicity of $u$, since the new quotient is their sum or their sum plus one. Thus
$$
 f(x+y)-f(x)-f(y)=\sum_{j=0}^{y-1}(u(x+j)-u(j))\ge y u(x).
 \tag{3}
$$

### Integer root comparisons

We prove $F(v)\le f(n)$ for every nonnegative vector of total $n$, by strong induction on $n$. The balanced vector and a vector of support at most one satisfy equality. In all other cases, choose a largest part $x$ and smallest part $s$ with $x-s\ge2$. Denote the remaining $d-2$ parts by $m$, and let $t$ consist of $s$ and $m$, with $y=\sum_i t_i=n-x\ge1$. Transferring one unit from $x$ to $s$ gains
$$
  (x-s-1)e_{k-2}(m)
$$
in $e_k$ and loses $u(x-1)-u(s)=\sum_{j=s}^{x-2}w(j)$ in the branch sum. If the net change is nonnegative, perform this transfer and repeat. The sum of squares of the parts strictly decreases. A balanced vector or a transfer with negative net change eventually occurs.

In the latter case we must have $s<\lceil(x-2)/d\rceil$. Indeed, otherwise (2) implies each $w(j)\le\binom{d-2}{k-2}s^{k-2}\le e_{k-2}(m)$, because all entries of $m$ are at least $s$. Consequently $ds\le x-3$, which for $d\ge3$ gives $x-s-1\ge x/2\ge x/(k-1)$. Using nonnegativity and monotonicity of $u$, a strictly losing transfer implies
$$
 e_{k-2}(m)<\frac{u(x-1)-u(s)}{x-s-1}\le \frac{(k-1)u(x)}x.
$$
The identity $(k-1)e_{k-1}(t)=\sum_i t_i e_{k-2}(t\setminus t_i)$ now gives
$$
 x e_{k-1}(t)\le \frac{xy}{k-1}e_{k-2}(m)\le y u(x).
$$
Here removing a smallest entry $s$ maximizes $e_{k-2}$ of the remaining entries. The induction hypothesis on $t$, padded by one zero to length $d$, gives $\sum_i f(t_i)+e_k(t)\le f(y)$. Hence
$$
 F(v)\le f(x)+f(y)+x e_{k-1}(t)\le f(x+y)
$$
by (3). This finishes the vector induction. Finally apply the vector inequality and induction to each branch of an arbitrary host to prove its copy count at most $f(n)$. The even host attains this value by definition.

## File C/one-or-two-proof.md

# Finite extremality when every target branch has one or two leaves

**Theorem.** Let $d\ge3$, $d<k\le2d$, and $n\ge k$. For every admissible $d$-ary host $T$ with $n$ leaves, $c(E_k^d,T)\le c(E_k^d,E_n^d)$. The target has $d$ branches, of which $r=k-d$ are cherries and $d-r$ are single leaves. No restriction is placed on host internal arities beyond the source convention.

**Provenance.** Branch C derived this on 2026-11-30 from its star-target proof. The underlying target and root-decomposition formula are due to Dossou-Olory and Wagner. The polynomial reduction uses the fact that each pair of leaves induces the unique cherry. No claim of literature priority is made.

Use $z$ as a formal indeterminate. All polynomial inequalities below are coefficientwise. Write $L(a)=a+\binom a2 z$ for $a\ge0$, so $L(0)=0$. With $f(n)=c(E_k^d,E_n^d)$, $f(0)=0$, and nonnegative integer branch sizes $a_i$, define
$$
 P(a)=[z^r]\prod_{i=1}^d L(a_i),\qquad F(a)=\sum_i f(a_i)+P(a).
$$
The coefficient chooses the target cherry positions, with an unordered pair in each chosen branch and one leaf elsewhere. Thus $F$ is the exact root score for even branches. The crossing term is zero whenever the host root has fewer than $d$ branches. Balanced splits give $F(a)=f(\sum_i a_i)$.

### Finite differences

Put $u(n)=f(n+1)-f(n)$ and $w(n)=u(n+1)-u(n)$. If $n=dq+h$ with $0\le h<d$, let $A(n)$ contain $h$ entries $q+1$ and $d-1-h$ entries $q$. Then
$$
 u(n)=u(q)+[z^r](1+qz)\prod_{v\in A(n)}L(v).
 \tag{1}
$$
Indeed, $L(q+1)-L(q)=1+qz$. If $h<d-1$, then
$$
 w(n)=[z^r](1+qz)^2\prod_{v\in B(n)}L(v), \tag{2}
$$
where $B(n)$ contains $h$ copies of $q+1$ and $d-2-h$ copies of $q$. If $h=d-1$, then
$$
 w(n)=w(q)+[z^r]zL(q+1)^{d-1}. \tag{3}
$$
The reason is that the sibling vectors are identical across the carry. In particular $w(n)\ge0$ by induction, and $u$ is nonnegative and nondecreasing.

A convenient envelope valid for every $t\ge0$ is
$$
 w(t)\le [z^r](1+az)^2 L(a)^{d-2},\qquad a=\lceil t/d\rceil.
 \tag{4}
$$
For (2) this follows immediately. In (3), $a=q+1$ and $v=\lceil q/d\rceil$ satisfies $2v\le a$ because $d\ge3$. Applying the induction bound to $w(q)$ and then $L(v)\le L(a)$, it suffices that
$$
 (1+vz)^2+z L(a)\le(1+az)^2.
$$
The linear bound is $2v+a\le2a$, and the quadratic bound is $v^2+\binom a2\le a^2$. Both follow from $2v\le a$. The base case is $w(0)=0$.

We have $u(a+b)\ge u(a)+u(b)$, by induction on $a+b$. Zero cases are immediate. In (1), align the large entries in the two sibling vectors disjointly when the residues sum to at most $d-1$, so the new sibling vector is their coordinatewise sum. If the residues sum to at least $d$, align so the union of large-entry positions is all $d-1$ coordinates, and subtract one from one overlapping coordinate $j$ after summing. The resulting vector is $A(a+b)$ up to permutation. Without the subtraction, $L(A_i+B_i)\ge L(A_i)+L(B_i)$ for each coordinate. With the subtraction, $A_j,B_j\ge1$, so $L(A_j+B_j-1)$ dominates both $L(A_j)$ and $L(B_j)$. In the rest of the product there is at least one other sibling coordinate, since $d\ge3$. Expanding that product at the summed values bounds the sum of the two original products of those remaining coordinates. Multiplying by the modified factor proves that the sibling product still dominates the sum of its two originals. The multiplier $1+\lfloor(a+b)/d\rfloor z$ dominates both original multipliers. Finally, for the $u(q)$ term in (1), use the induction hypothesis on the quotients and monotonicity to allow their carry. This proves superadditivity of $u$. In particular,
$$
 f(x+y)-f(x)-f(y)=\sum_{j=0}^{y-1}\{u(x+j)-u(j)\}\ge y u(x). \tag{5}
$$
In particular $f$ is superadditive.

### Root transfers

We prove $F(a)\le f(\sum_i a_i)$ for every integer branch vector. If some entry vanishes, $P=0$ and superadditivity of $f$ settles this vector. Balanced vectors give equality. Otherwise choose a largest entry $x$ and a smallest $s$ with $x\ge s+2$, so $s\ge1$. Put $\delta=x-s-1$, let $m$ denote the $d-2$ other entries, and put $y=s+\sum m_i$. A transfer of one unit from $x$ to $s$ increases the root coefficient by
$$
 \delta[z^r]K(x,s)\prod_{i\in m}L(i),
 \qquad K(x,s)=1+\tfrac{x+s-2}{2}z+\tfrac{s(x-1)}2z^2. \tag{6}
$$
This is the expansion of $L(x-1)L(s+1)-L(x)L(s)$ divided by $\delta$. The loss in the branch sum is $u(x-1)-u(s)=\sum_{j=s}^{x-2}w(j)$. Perform a transfer if its net change is nonnegative. This strictly reduces the sum of squares of the parts. It remains to bound vectors whose transfer loses.

**Near case.** In fact the transfer cannot lose when $\delta<x/(d-1)$. Indeed this implies $s\ge\lfloor x/2\rfloor$. For $s\le t\le x-2$, every entry of $B(t)$ in (2) is at most $\lceil(x-2)/d\rceil\le s$. The $q$ in (2) is at most $p=\lfloor(x-1)/d\rfloor$. In the carry case (4) gives the same bound with $a=(t+1)/d\le p$ and all its $L$ arguments at most $s$. The following coefficientwise estimate completes the comparison with (6):
$$
 (1+pz)^2\le K(x,s).
$$
For the quadratic term, $s\ge p$ and $x-1\ge 2p$ imply $s(x-1)\ge2p^2$. For the linear term we need $x+s-2\ge4p$. Since $p\le\lfloor(x-1)/3\rfloor$ and $s\ge\lfloor x/2\rfloor$, it is enough that
$$
 x+\lfloor x/2\rfloor-2\ge4\lfloor(x-1)/3\rfloor.
$$
For $x\ge7$ this follows from $\lfloor x/2\rfloor\ge(x-1)/2$ and $\lfloor(x-1)/3\rfloor\le(x-1)/3$. For $x=3,4,5,6$ the left sides are respectively $2,4,5,7$, and the right sides $0,4,4,4$. These cover all $x$ since $x\ge s+2\ge3$. Thus for every $t$ in the loss sum, $w(t)\le[z^r]K(x,s)\prod_{i\in m}L(i)$, and the transfer cannot lose.

**Far case.** Suppose the transfer loses. Then $\delta\ge x/(d-1)$. For positive $x,s$ we have
$$
 L(x)L(s)\le xs K(x,s).
$$
The constant and linear coefficients are equal and the quadratic bound is $(x-1)(s-1)/4\le s(x-1)/2$. Therefore a losing transfer gives
$$
 \frac{\delta}{xs}P(a)\le \delta[z^r]K(x,s)\prod_{i\in m}L(i)
 <u(x-1)-u(s)\le u(x).
$$
Consequently $P(a)\le (xs/\delta)u(x)\le (d-1)s\,u(x)\le y u(x)$. Superadditivity of $f$ bounds the sum of all branch scores except $f(x)$ by $f(y)$. Equation (5) then gives $F(a)\le f(x)+f(y)+y u(x)\le f(x+y)$. This proves the root comparison in every case.

For any arbitrary host use induction on its number of leaves. Its root-spanning count equals $P(a)$ regardless of its branch shapes, since all leaf pairs induce cherries. Its within-branch contributions are bounded by the $f(a_i)$. The root comparison completes the induction, and the even host attains equality.

## File C2/finite.py

def choose2(n):
    return n*(n-1)//2


def solve(data):
    bound = data["smallest_branch_limit"]
    max_x = 2*bound + 3
    star = [0, 0]
    target = [0, 0]
    for n in range(2, max_x+2):
        a = n//3
        b = (n+1)//3
        c = (n+2)//3
        star.append(star[a]+star[b]+star[c]+a*b*c)
        span = star[a]*choose2(b)*choose2(c) + choose2(a)*star[b]*choose2(c) + choose2(a)*choose2(b)*star[c]
        target.append(target[a]+target[b]+target[c]+span)
    pairs = 0
    triples = 0
    negatives = 0
    gain_min = None
    minima_by_s = []
    for s in range(2,bound+1):
        min_s = None
        for x in range(s+2,2*s+4):
            delta = x-s-1
            mixed = choose2(x-1)*(star[s+1]-star[s]) - (x-1)*star[s] + s*star[x-1] - (star[x]-star[x-1])*choose2(s)
            product_change = delta*s*(x-1)//2
            loss = (target[x]-target[x-1])-(target[s+1]-target[s])
            pairs += 1
            if mixed < 0:
                negatives += 1
            for m in range(s,x+1):
                gain = star[m]*product_change+choose2(m)*mixed-loss
                if gain < 0:
                    return {"failure":[s,m,x,gain]}
                if min_s is None or min_s > gain:
                    min_s = gain
                if gain_min is None or gain_min > gain:
                    gain_min = gain
                triples += 1
        minima_by_s.append(min_s)
    return {"smallest_branch_limit":bound,"pairs":pairs,"sorted_vectors":triples,"failures":0,"min_gain":gain_min,"negative_mixed":negatives,"minimum_gain_for_each_s":minima_by_s}

## File C2/family.py

def choose2(n):
    return n*(n-1)//2


def solve(data):
    low = data["low"]
    high = data["high"]
    max_x = 2*high + 3
    star = [0,0]
    eight = [0,0]
    nine = [0,0]
    for n in range(2,max_x+2):
        a = n//3
        b = (n+1)//3
        c = (n+2)//3
        star.append(star[a]+star[b]+star[c]+a*b*c)
        span8 = choose2(a)*star[b]*star[c]+star[a]*choose2(b)*star[c]+star[a]*star[b]*choose2(c)
        eight.append(eight[a]+eight[b]+eight[c]+span8)
        nine.append(nine[a]+nine[b]+nine[c]+star[a]*star[b]*star[c])
    pairs = 0
    triples = 0
    minimum8 = None
    minimum9 = None
    for s in range(low,high+1):
        for x in range(s+2,2*s+4):
            us = star[s+1]-star[s]
            ux = star[x]-star[x-1]
            mixed = choose2(x-1)*us - (x-1)*star[s] + s*star[x-1] - ux*choose2(s)
            same = star[x-1]*us - ux*star[s]
            if mixed < 0 or same < 0:
                return {"failed_kernel":[s,x,mixed,same]}
            gain8 = star[s]*mixed + choose2(s)*same - (eight[x]-eight[x-1]) + (eight[s+1]-eight[s])
            gain9 = star[s]*same - (nine[x]-nine[x-1]) + (nine[s+1]-nine[s])
            if gain8 < 0 or gain9 < 0:
                return {"failed_transfer":[s,x,gain8,gain9]}
            if minimum8 is None or gain8 < minimum8:
                minimum8 = gain8
            if minimum9 is None or gain9 < minimum9:
                minimum9 = gain9
            pairs += 1
            triples += x-s+1
    return {"low":low,"high":high,"pairs":pairs,"triples_by_monotonicity":triples,"min8":minimum8,"min9":minimum9}

## File C2/family-input-100-124.json

{"low":100,"high":124}

## File C2/family-input-125-149.json

{"low":125,"high":149}

## File C2/family-input-150-174.json

{"low":150,"high":174}

## File C2/family-input-175-199.json

{"low":175,"high":199}

## File C2/family-input-2-24.json

{"low":2,"high":24}

## File C2/family-input-25-49.json

{"low":25,"high":49}

## File C2/family-input-50-74.json

{"low":50,"high":74}

## File C2/family-input-75-99.json

{"low":75,"high":99}

## File C2/family-output-100-124.json

{"low":100,"high":124,"pairs":2850,"triples_by_monotonicity":170225,"min8":2577482136,"min9":7131876264}

## File C2/family-output-125-149.json

{"low":125,"high":149,"pairs":3475,"triples_by_monotonicity":250850,"min8":10656627378,"min9":37265736244}

## File C2/family-output-150-174.json

{"low":150,"high":174,"pairs":4100,"triples_by_monotonicity":347100,"min8":30963644650,"min9":131710865020}

## File C2/family-output-175-199.json

{"low":175,"high":199,"pairs":4725,"triples_by_monotonicity":458975,"min8":74666643133,"min9":365450563909}

## File C2/family-output-2-24.json

{"low":2,"high":24,"pairs":345,"triples_by_monotonicity":3956,"min8":1,"min9":0}

## File C2/family-output-25-49.json

{"low":25,"high":49,"pairs":975,"triples_by_monotonicity":22100,"min8":751684,"min9":584860}

## File C2/family-output-50-74.json

{"low":50,"high":74,"pairs":1600,"triples_by_monotonicity":55850,"min8":53141210,"min9":79728760}

## File C2/family-output-75-99.json

{"low":75,"high":99,"pairs":2225,"triples_by_monotonicity":105225,"min8":499646106,"min9":1063030058}

## File C2/finite-input.json

{"smallest_branch_limit":29}

## File C2/finite-output.json

{"smallest_branch_limit":29,"pairs":490,"sorted_vectors":6426,"failures":0,"min_gain":4,"negative_mixed":0,"minimum_gain_for_each_s":[4,12,32,319,494,810,4634,2835,3946,18068,11800,15116,53494,37780,46016,169398,88506,104330,343328,190547,219356,642306,378912,428470,1554662,629208,702100,2115360]}
