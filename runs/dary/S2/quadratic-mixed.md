# A quadratic-width region for every target residue

**Proposed partial theorem.** Fix integers p≥16 and d≥64(p+1). For every b=0,…,d−1, k=dp+b, n≥k and every admissible n-leaf d-ary host T, c(E_k,T)≤F_k(n). This is an all-host finite inequality. In particular, there exist arbitrary genuinely unequal target root branches in the family, and its maximum target sizes have order d². Combining the prior growing-arity theorem, one may instead take any p≥2 and d≥8192(p+1). This result leaves fixed small arities and arbitrarily high targets open.

The argument is by S2, using the coordinator's growing-arity proof structure, shifted star curvature, and E2's mixed transfer kernel. The new estimate is an elementary geometric-mean bound on the root elementary symmetric polynomial and its first derivative. Dhruv chose the uniform higher-arity research direction.

Both child target widths i=p,p+1 are stars and are already known extremal at every host size. Set a_i=binom(d,i)/(d^i−d), w(i)=i(d−i)/(d−1), E_i^0=(1−d^(1−i))(i²−w(i)), and D_i=i²−E_i^0≥w(i)≥63p/64. Here i≤d/64. For general j use a_j,L_j as defined in coordinator/eventual.md, so E_i^0=L_i. Write F,U,W for the exact even-host counts and their first two forward differences.

Consider any noncentered even-child root with min s≥p, max x≥s+2. Smaller s has zero crossing and is bounded by superadditivity. By coordinator/growth.md it suffices to deal with x<R(s+p), R=(p+1)/(p−1/(d−1)); elsewhere one obtains either a nondecreasing inward transfer or direct domination by F_k(n). When x≤d(p−1), all balanced children of every capacity under consideration are ≤p−1, so neither child target star has a contained copy there. Its entire count equals the pure hierarchy B (one leaf per occupied slot). The strong comparison of B2/strong.md, multiplied by the remaining nonnegative branch polynomials, proves a nondecreasing transfer. No within parent loss is possible in this range since x<k.

Hence take x>d(p−1). From comparability,

s/d > ((p−1/2)(p−1)/(p+1))−p/d = p−5/2+3/(p+1)−p/d > p−3.

Consequently for every t≥s the integer h=floor(t/d) is at least p−3≥13p/16. We will use δ=1/(4p).

**Geometric-mean estimate.** For d' nonnegative numbers all equal to h or h+1 with h≥1, let μ be their arithmetic mean. Their elementary symmetric polynomial at index l satisfies

e_l≥binom(d',l) μ^l (1−l/(8h²)).

Indeed the arithmetic mean over the binom(d',l) products exceeds their geometric mean, which is the l-th power of the geometric mean of the d' entries. For a uniformly chosen entry A, Taylor's inequality for log on [h,h+1] gives E log A≥log μ−Var(A)/(2h²)≥log μ−1/(8h²). Exponentiate and use exp(−z)≥1−z. All target indices here satisfy 0≤l≤d'.

Apply it first to all d child sizes of total t. The root crossings alone give the lower bound. Then apply it to the d−1 siblings of the size-h slot incremented when increasing t to t+1. With r=t mod d, their mean h+r/(d−1) is at least t/d. The crossing contribution to U_i(t) from these siblings is e_(i−1); the within increment is nonnegative. The normalizations for the two applications are
binom(d,i)/d^i=(1−d^(1−i))a_i and binom(d−1,i−1)/d^(i−1)=i(1−d^(1−i))a_i. Thus at all t≥s,

F_i(t)≥a_i t^i(1−δ),   U_i(t)≥i a_i t^(i−1)(1−δ).

The relative loss in either bound is at most i/(8h²)+d^(1−i). The first part times p is ≤272/1352 since p≥16 and h≥13p/16. The second times p is ≤1/100 since i≥16 and d≥64p. Their sum is below 1/4. These bounds include the difference between the root density and the full a_i.

The shifted star estimate is W_i(t)≤a_i L_i (t+2)^(i−2), proved by Maclaurin on the unchanged d−2 slots at a noncarry and recurrence at a carry in cutoffs/shift.md. Since t≥d(p−3) and i−2≤p, (1+2/t)^(i−2)≤1+4p/t≤1+1/(10p); here use the geometric-series majorant for 2p/t≤1/2 and 40p²≤64(p+1)(p−3) at p≥16. Therefore W_i(t)≤a_i L_i (1+1/(10p)) t^(i−2). We also use the global upper F_i(t)≤a_i t^i for both star widths, already proved by blow-up plus the known asymptotic inducibility.

**Transfer estimates.** Put H=a_k(d^k−d), the sum of products of the a_i over distinct target branch assignments. On moving one leaf from x to s, for each of the d-slot assignments the telescoped summand at t=s,…,x−2 is
(U_i(t)U_j(s)−W_i(t)F_j(s)) Π F_l(m_l),
where i,j are target widths at x,s and the k−i−j leaves remaining are selected from the static d−2 slots. This identity follows by writing U_j(s)F_i(x−1)−U_i(x−1)F_j(s), subtracting its symmetric endpoint sum at t=s, and telescoping; symmetric endpoint terms cancel upon summing assignments. Pair the two orders when i≠j. Write u=t/s≥1. The normalized equal-width lower coefficient, on removing a_i² s^(2i−2)u^(i−2), is i²(1−δ)^2 u−L_i(1+1/(10p)). The symmetrized unequal-width lower coefficient, on removing a_p a_(p+1)s^(2p−1)u^(p−2), is

[ p(p+1)(1−δ)^2 (u²+u) − L_(p+1)(1+1/(10p))u −L_p(1+1/(10p)) ] /2.

Both expressions are nondecreasing for u≥1. For the second this follows from 3p(p+1)(1−1/(4p))²>(p+1)²(1+1/(10p)), valid for p≥16. At u=1 the ideal equal and unequal lower constants are D_i and (D_p+D_(p+1)−1)/2. Their losses are at most (1/(2p)+1/(10p))(p+1)² in either case, using L_i≤i². Even the smaller ideal value is at least (63/64)p−1/2. Thus after subtracting the loss all coefficients are ≥p/4; divide by p and use p≥16, 1/(2p)≤1/32 and (1+1/p)²≤(17/16)². The remaining powers of u are at least one and Π F_l(m_l)≥(1−δ)^(d−2)Π a_l s^l since m_l≥s. In total the crossing gain at each t is ≥ H(p/4)2^(2−d)s^(k−2).

The shifted parent bound is W_k(t)≤a_k L_k(t+k)^(k−2), depending only on star extremality for the child widths and induction on the numeric host, as proved in cutoffs/shift.md. Because s≥d(p−3), k/s≤(p+1)/(p−3)≤17/13. Also t/s<x/s<R(1+p/s)<2 for p≥16,d≥64(p+1), from R≤(p+1)/(p−1/2) and p/s≤p/[d(p−3)]. Thus (t+k)/(ds)≤4/d≤1/2, and

W_k(t)/(H s^(k−2))≤2(p+1)²(4/d)^(k−2)≤2(p+1)²2^(2−k).

Here d^k−d≥d^k/2 and L_k≤k². This upper bound is ≤(p/4)2^(2−d), since 2^(k−d)≥8(p+1)²/p for p≥16,d≥3. Consequently crossing gains cover the entire within loss Σ_t W_k(t). Every noncentered root either is directly dominated by F_k(n) or can undergo an inward move whose score does not decrease. Iterating decreases the sum of squared capacities. Replacing arbitrary child hosts through star extremality and same-width induction on strictly smaller host size proves the claimed source inequality including lower-degree roots via padding.

For 2≤p≤15 and d≥8192(p+1), the criterion of cutoffs/growing-arity.md applies: 2(128(p+1)^3+p)/(p−1)≤8192(p+1), as follows from (p+1)²/(p−1)=p+3+4/(p−1)≤22 in this range and 2p/((p−1)(p+1))≤2. At p≥16 the present theorem already suffices. All numerical constants are sufficient bounds, not asserted optimal.
