Selected mathematical claims, with each separate verdict requested. Discovery code and raw results fixed in Git a4e4801a9d8b16b359750e93ffbbd4286202426e. All previous accepted results can be used where appropriate.

## coordinator/marked-cells.md fa284e5154e87bca5b66302be20ebe4695f43e05518d34d33dc7e21dccdccff9

# All intermediate mixed target widths in a block of host sizes

**Transfer theorem.** Fix d≥3, i≥1, h≥1, P=d^h, k=iP+b, 0≤b≤P. Fix an integer n≥k. Suppose the original source extremality holds for the single base target E_(iP) at this host size n. Then it holds at k whenever
* n≤(i+1)P for arbitrary i;
* n≤(d−1)P for i=1; or
* n≤dP for 2≤i<d.
There is an exact incidence bound here which controls every b, including all mixed child-width residues, without requiring a one-leaf transfer of the host partition. Let L=c(E_i,E_(i+1))>0. For any n-leaf host T with n≥iP,
   L^b c(E_(iP+b),T) ≤ B(h,b,n−iP) c(E_(iP),T).
The bound holds for **all n**. The listed ranges are where equality for the even host is established. The polynomial factor B is specified below and is independent of T.

**Weighted marking problem.** Give the P slots of a perfect d-ary rooted tree of height h nonnegative integer weights a_l. Select b distinct slots. At every branching of the fixed skeleton require the mark counts in all its child subtrees to differ by at most one. The weight of a selection is the product of the weights in marked slots, including weight 1 for the empty selection. For fixed total weight t, the maximum possible sum of these weights, denoted B(h,b,t), is attained by distributing t as evenly as possible at every split of the skeleton. This remains true for t>P and b=0,P. To prove it use the single-level coefficient-lifting argument of B2/strong.md and frontier/theorem.md, starting at the last level with columns b=0,1 given by 1 and a. The pair 1+za has nonnegative strong two-capacity transfer, whose only nonzero coefficient is z² times the capacity gap minus one; its column ratio is nondecreasing. Recursively the optimal child weights provide adjacent-column ratio order and strong two-capacity transfer for all accessible b=0,...,d^l. Indeed the consecutive columns at the next level are consecutive coefficients of one product, including at a carry; the ordered-sibling argument uses only the previous pair properties and their nested positive supports. At the top endpoint there is just a product of identical high widths. Arbitrary unequal distributions within each child are bounded by induction because all coefficients are nonnegative. Pair balancing of the d capacity totals then gives the even allocation. The resulting B is nondecreasing in t, e.g. from the monotone functions at each successive level.

**Incidences in a general host.** An induced copy S' of E_(iP+b) has a canonical perfect upper skeleton of h full levels; below this there are P target cells. Exactly b cells have i+1 leaves and the rest have i. Their large-cell positions form a balanced mark selection on that skeleton by the recursive source definition. For each S' keep the i leaves in every ordinary cell and choose a successful i-leaf subset in every large cell. This gives exactly L^b distinct canonical nested pairs S⊂S' with S inducing E_(iP). The top skeleton is preserved because each cell retains at least one leaf. Distinguish these canonical incidences even if some other S⊂S' might also induce the base tree.

Conversely, fix an induced base copy S. Its top h levels are determined by leaf sets and their lowest common ancestors. For each slot l take the subtree of the actual host rooted at the immediate child of the last upper branching vertex in the direction of the i selected leaves of that slot. These P physical subtrees are disjoint. Set a_l to the number of unused leaves in that physical subtree which, added individually to the i selected leaves, yield E_(i+1) in the slot. This is intrinsic to S and gives Σa_l≤n−iP. A canonical extension chooses one such leaf in each of b distinct balanced-marked slots. Conversely these choices do induce the required E_(iP+b), as they do not alter the upper branching vertices and all balanced mark arrangements are isomorphic under the perfect skeleton's permutations. Every canonical incidence is counted exactly once from S by its b extra leaves. The weighted marking bound proves the displayed inequality. At b=P the top skeleton of E_((i+1)P) is still canonical at depth h, with all terminal cells large.

**Equality on the even host.** In each of the stated ranges the even host has a perfect upper skeleton of height h; each of its terminal capacities n_l is floor(n/P) or ceil(n/P), and the larger capacities are distributed evenly at every intervening level. This follows by repeatedly dividing interval counts into d balanced parts, or by assigning the n consecutively numbered leaves to residue classes modulo d^h level by level. When n≤(i+1)P, every base copy must cross each upper fork since the largest available child at a node expecting i d^r leaves has size at most (i+1)d^(r−1)<i d^r. In the extended i=1 case replace i+1 by d−1, and in the extended i≥2 case replace it by d; both strict inequalities still hold. Therefore every base copy selects precisely i leaves from each of these P cells, realizing E_i. When n≤(i+1)P the single remaining leaf in any unsaturated cell completes the original E_(i+1). When i=1 any additional leaf forms the cherry. When 2≤i<d and n≤dP, each terminal even host is a star, so any extra leaf produces the (i+1)-star. Thus in all those cases a_l=n_l−i independently of S. These capacities exactly give the recursively even distribution of n−iP on P slots: subtracting i per terminal cell subtracts equally from every sister subtree at every depth. Every S attains the marking maximum. Incidence equality for E_n and the assumed inequality at iP complete the proof.

**Examples of unconditional source-level consequences.** In the ternary case, for every P=3^h and any k,n in the same interval [P,2P] or [2P,3P] with k≤n, the even host is optimal. The two base columns P and 2P were independently reviewed; the target may now have arbitrary digits between the endpoints. The same argument works whenever the base iP belongs to a proved family. For all d≥3 the reviewed 1,2 seeds give the full bands P≤k≤2P, k≤n≤(d−1)P and 2P≤k≤3P, k≤n≤dP. With the S2 star-seed extension through i=d, the ranges additionally cover 2P≤k≤n≤dP. These are finite extremality statements for arbitrary bounded-degree hosts, with k,n jointly unbounded. Host sizes outside the equality ranges still obey the one-sided incidence bound. They require a separate comparison to the true even-host count.

Derivation by the coordinator, following the source-level one-deletion recurrence, E3's perfect ternary one-extension example, and the first-window hierarchical comparison. Dhruv directed exploration of the mixed target-size mechanism. This argument is a partial result, subject to independent review.

## coordinator/one-extension.md af63c49b843784266b1ed31a50ad51f3fc577dc5c13c9f74fc6c450de80497b3

# Transferring a genuine mixed-width target from its predecessor

**Theorem.** Fix integers d≥3, i≥1, h≥1, P=d^h, k=iP, and k+1≤n≤(i+1)P. If the even host on n leaves maximizes copies of E_k^d over all admissible n-leaf hosts, then it also maximizes copies of E_(k+1)^d at that n. No hypothesis concerns other host sizes. At every size in this band the exact relation is
    L(i+1) F_(k+1)(n)=(n−k) F_k(n),
where L(i+1)=c(E_i,E_(i+1))≥1. Thus, even when k+1 has two distinct root child widths, this is an actual target-size induction on an interval with unbounded host excess. As an extended special case at i=1 one may use n≤(d−1)P. At 2≤i<d one may use n≤dP.

For the proof count nested pairs of leaf sets S⊂S' at fixed host T, with S' inducing E_(k+1), S inducing E_k, and |S|=k. Inducing in two stages gives the same rooted shape as inducing directly: the root is the lowest common ancestor of selected leaves and suppressing unary vertices preserves branching among surviving leaves. Each S' has exactly L(i+1) such deletions. Indeed for k+1=dj+1 its branches are j,...,j,j+1, and to realize E_k all branches must survive with sizes j. The removed leaf must come from the larger branch; deleting from another branch either gives the wrong degree or the wrong child-size multiset. A (k)-subset cannot fit wholly in one child since dj>j+1 for d≥3 and j≥1. Repeating at each exceptional branch through h levels proves L(k+1)=L(i+1), consistent with B/diagonals.md. For i=1, E_2 is a cherry and L(2)=2. Therefore
    L(i+1)c(E_(k+1),T) ≤ (n−k)c(E_k,T).

At E_n the top h levels split fully, and the P terminal cells have sizes i or i+1. For example this follows inductively from the balanced split by quotient and remainder, or by assigning labels 0,...,n−1 by their base-d residues at depth h. Every leaf set S inducing E_k crosses each required upper fork: at a node expecting i d^r leaves with r≥1, each single child contains at most (i+1)d^(r−1)<i d^r leaves. Thus exactly i leaves of S are in each terminal cell, inducing E_i there. Every extra leaf lies in an (i+1)-leaf cell and fills that entire E_(i+1) cell. The resulting S' induces E_(k+1); the single exceptional cell can occupy any terminal position, since the perfect upper skeleton acts transitively on its P positions. Consequently every possible one-leaf extension counts, yielding equality in the incidence bound for the even host. The assumed finite extremality at k then transfers the inequality to all hosts at k+1.

For i=1 and n≤(d−1)P, all terminal cells have at most d−1 leaves, so no upper fork of the perfect target can be skipped by the same size argument. Any extra leaf joins the one selected leaf of its cell to give the cherry. For 2≤i<d and n≤dP all terminal cells have size ≤d and hence are stars; i selected leaves and any extra leaf give the (i+1)-star. The strict no-skip comparison is d<i d at the terminal parent. These prove the larger bands, also when terminal capacities vary by one. The cases n<k+1 require only the zero count convention. Taking i=1 or 2 uses the reviewed homogeneous all-arity theorems; with other seeds it applies wherever the stated hypothesis is known. This argument is due to the coordinator; the earlier one-deletion recurrence and E3's special count at perfect ternary targets motivated the question.

## mixed-seed/theorem.md ffca4216767f92bb6b5ceacc530f95e44ab8e80f5c85bd5b0b4649cca8fe799e

# A least failing ternary target must have two different child widths

Let P(j) denote the original unrestricted-host and all-host-size ternary assertion for width j. Under the cited mixed local inheritance and the finite certificates below, for any j≥3 the following implication holds. Suppose P(v) and P(v+1) for all positive v on the chain j,floor(j/3),floor(j/9),... . Then P(3j) holds, and in fact so does P((3^h)j) for every h≥1. The finite small columns through 12 are already established. In particular, if the unrestricted ternary result is false, the least failing target width cannot be divisible by 3. This excludes the entire residue zero *for the first failure*. It does not assert general-host extremality of every multiple of three unconditionally.

Use X_j=F_j+z F_(j+1), G_j=Σ_(b=0)^3 F_(3j+b) z^b, K_j(m)=X_j(m)^2−X_j(m−1)X_j(m+1), Z=floor((m+1)/3). The local pair property is K_j(m)≥0 and X_j(Z)K_j(m)≥Δ²G_j(m−1), coefficientwise for every m≥1. By S2/mixed-local.md the property propagates from the lower pair at p=floor(j/3) given P(p),P(p+1),P(j),P(j+1), for j≥18. For 6≤j≤17 the same proof applies whenever q=floor(m/3)≥4(j+1). Indeed at a mixed carry its potential obstruction is bounded below by (u/l)[q/(q+u−1)+(q+1−l)/q], where u∈{j,j+1} and l≤p+1. The hypotheses p≥2,u≥3p imply u/l≥2, q≥4u giving the two bracket terms at least 4/5 and 7/8. Thus their product sum exceeds 3. Off carry at residue 1 the only extra restriction is q(2u−3ζ)≥(2ζ−2)u with ζ≤p+1; this follows from 2u−3ζ≥3p−3 and q≥4u. Residue 2 uses the harmonic estimate valid at all q≥u. The remaining arguments require only p≥2. Check smaller m=1,...,12(j+1)+2 at each such j directly by the genuine balanced recurrence. The extra last few rows are harmless overlaps.

**Base pairs 1 through 5.** For a pair of exponents i,l∈{j,j+1}, and S>3(j+1), set
    B(i,l)=il(1−max(i,l)/S)^(i+l−2)−(E_i+E_l)/2,
    E_i=L_i(1+(i−1)/S)^max(0,i−2).
Here L_1=0. In the coefficient of K_j at center m≥S, take the contribution per orientation averaged with its reversed orientation. After division by a_i a_l m^(i+l−2) this is at least B(i,l). Expand via the symmetric form of K=Δ_−X Δ_+X−X Δ²X. Use U_i(m−1),U_i(m)≥i a_i(m−i)^(i−1), F_i(m)≤a_i m^i, and W_i(m−1)≤a_i L_i(m+i−1)^(i−2) from cutoffs/shift.md. For i=1 the increment is exactly one and the second difference vanishes. These bounds require only the already established small child extremality. Whenever B>0, the additional factor F_h(Z) in X_j(Z)K_j(m) contributes at least a_h m^h ((1−3h/S)/3)^h by the lower falling-factorial bound. For k=3j+b, average B(i,l)((1−3h/S)/3)^h over distinct assignments of the b larger and 3−b smaller widths to the three slots (i,l,h). This is a lower bound after division by H m^(k−2), H=a_k(3^k−3). The parent upper bound after normalization is L_k(1+(k−1)/S)^(k−2)/(3^k−3). The program radius.py verifies strict separation and positivity for each orientation average. It uses each assignment once, even if the swapped assignment is identical.

For j=1,b=0 the available and required leading coefficients coincide: here K for F_1 equals 1, and M_1 K≥W_3 is the exact elementary scalar base in S2/perfect.md. For all other cases the fixed thresholds in the order b=0,1,2,3 are (exact,64,32,32), (48,96,192,192), (256,512,512,512), (320,1280,1280,1280), (1536,12288,24576,24576). For each j,b below its S use check.py to compute the three actual K coefficients, the four coefficients after multiplication by X_j(Z), and each needed W. For every m≥the largest threshold at a base j, positivity of the K coefficients comes from the positive B estimates in the relevant b columns (and the exact scalar for j=1). The 292 bounded jobs include all twelve small-quotient patches and each unreplaced base case. Each exited zero and passed. Job list test.json, inputs, outputs, source, and diagnostics are kept locally.

Induction along the indicated chain now establishes the local pair property at j. Extract the constant coefficient for the two scalar inequalities K_(F_j)≥0 and M_(F_j) K_(F_j)≥W_(3j). As j≥3, the comparable/far partition theorem in S2/perfect.md uses precisely P(j) and these scalar inequalities to give P(3j). The third scalar inequality F_j(m)K_(F_j)(m)≥2W_(3j)(m−1) follows from F_j(m)≥2F_j(Z) as in that paper. Consequently homogeneous propagation continues for all powers with this seed j without needing any additional nearby mixed targets. At a least failing target 3j with j≥3 all chain hypotheses are strictly smaller targets. This completes the claimed implication; the other small multiples are covered by established results.

This combines S2's recursive mixed determinant and scalar induction with the coordinator's bounds, finite base certification, and exceptional small-quotient patch. It does not settle the two remaining mixed child-width cases.

## mixed-seed/radius.py 12baadfaf24c855840b440c9b5cca866b9e2bad0ac466131032ec6e54b1af5d4

def rat(a,b):
    x,y=abs(a),abs(b)
    while y:
        x,y=y,x%y
    if b<0:
        x=-x
    return [a//x,b//x]

def mul(u,v):
    return rat(u[0]*v[0],u[1]*v[1])

def sub(u,v):
    return rat(u[0]*v[1]-v[0]*u[1],u[1]*v[1])

def smul(c,v):
    return rat(c*v[0],v[1])

def add(u,v):
    return rat(u[0]*v[1]+v[0]*u[1],u[1]*v[1])

def power(u,h):
    return rat(u[0]**h,u[1]**h)

def less(u,v):
    return u[0]*v[1]<v[0]*u[1]

def constant(d,j):
    scale=d**(j-1)
    b=j%d
    return rat((scale-1)*(j*j*(d-1)-b*(d-b)),scale*(d-1))

def envelope(d,i,s):
    return mul(constant(d,i),power(rat(s+i,s),i-2))


def normalized(i,l,s):
    low=smul(i*l,power(rat(s-max(i,l),s),i+l-2))
    ei=mul(constant(3,i),power(rat(s+i-1,s),max(0,i-2)))
    el=mul(constant(3,l),power(rat(s+l-1,s),max(0,l-2)))
    return sub(low,mul(rat(1,2),add(ei,el)))

def solve(data):
    j=data['j']
    b=data['b']
    k=3*j+b
    if j==1 and b==0: return {'j':j,'b':b,'exact_scalar_base':True}
    s=4*(j+1)
    for a in range(40):
        good=True
        total=[0,1]
        count=0
        for a1 in range(2):
            for a2 in range(2):
                a3=b-a1-a2
                if 0<=a3<=1:
                    i,l,h=j+a1,j+a2,j+a3
                    B=normalized(i,l,s)
                    if B[0]<=0:good=False
                    term=mul(B,power(rat(s-3*h,3*s),h))
                    total=add(total,term)
                    count+=1
        parent=mul(mul(rat(count,3**k-3),constant(3,k)),power(rat(s+k-1,s),k-2))
        if good and less(parent,total):return {'j':j,'b':b,'S':s}
        s=2*s
    return {'incomplete':[j,b]}

## mixed-seed/check.py da9dad7d185e4be84d626613c23fc4ff6d55a5257a9c7ec6a349a8541cd41de1

def value(d, n, k, memo):
    if k == 0:
        return 1
    if k > n:
        return 0
    if k == 1:
        return n
    if k == n:
        return 1
    key = (n,k)
    if key in memo:
        return memo[key]
    a = n // d
    r = n % d
    part = [a] * (d-r) + [a+1] * r
    ans = score(d,part,k,memo)
    memo[key] = ans
    return ans

def score(d,part,k,memo):
    if k == 1:
        return sum(part)
    m = k // d
    b = k % d
    within = 0
    coeff = [1] + [0]*b
    for x in part:
        within += value(d,x,k,memo)
        u = value(d,x,m,memo)
        v = value(d,x,m+1,memo) if b else 0
        for j in range(b,0,-1):
            coeff[j] = coeff[j]*u + coeff[j-1]*v
        coeff[0] = coeff[0]*u
    return within + coeff[b]


def solve(data):
    j,bs,lo,hi=data['j'],data['bs'],data['lo'],data['hi']
    memo={}
    for m in range(lo,hi+1):
        f,g=[value(3,m,i,memo) for i in [j,j+1]]
        a,e=[value(3,m-1,i,memo) for i in [j,j+1]]
        c,h=[value(3,m+1,i,memo) for i in [j,j+1]]
        K=[f*f-a*c,2*f*g-a*h-e*c,g*g-e*h]
        if min(K)<0: return {'Kfail':[m,j,K]}
        z=(m+1)//3
        k0=value(3,z,j,memo)
        k1=value(3,z,j+1,memo)
        coeff=[k0*K[0],k0*K[1]+k1*K[0],k0*K[2]+k1*K[1],k1*K[2]]
        for b in bs:
            k=3*j+b
            parent=value(3,m+1,k,memo)-2*value(3,m,k,memo)+value(3,m-1,k,memo)
            if coeff[b]<parent:return {'Mfail':[j,b,m,coeff[b],parent]}
    return {'j':j,'bs':bs,'lo':lo,'hi':hi,'ok':True}

## S2/mixed-local.md 946fc42375ccc50faba45efbff46413cb10dfa28c5cb6eed9ef42d6e148ab30d

# Mixed local curvature transfer for projective widths

Candidate inductive implication, internal proof. It alone does not imply all root partitions are bounded. Write F_i, U_i, W_i as in perfect.md. Set X_p(n,z)=F_p(n)+zF_{p+1}(n). Let G_p(n,z)=sum_{v=0}^d z^v F_{dp+v}(n); its root score at a balanced partition is sum of the contained G_p plus product of X_p. All polynomial comparisons are coefficientwise. Let K_Y(m)=Y(m)^2−Y(m−1)Y(m+1), W_Y(m−1)=Y(m+1)−2Y(m)+Y(m−1). Define M_Y(m) as the pure M from perfect.md, using the polynomial Y at each unchanged sibling size.

Fix j=dp+b, 0≤b<d, with p≥2d−3 and (d/2−1)p≥d. In particular p≥6 suffices at d=3. Assume finite extremality for widths p,p+1,j,j+1 and the lower-column local inequalities K_X≥0, M_X K_X ≥ W_{G_p} for X=X_p. All host parameters of those premises are unrestricted. Then Y=X_j satisfies K_Y≥0 and M_Y K_Y≥W_{G_j}. Neither target dp+b nor the induction through all j is asserted without the hypotheses. In operation the already needed smaller P(j),P(j+1) would be available in a least-failing-target argument at target dj+a.

## Extra room from d-fold expansion

At m=dq+r the factor M_X(m) has d−2 sibling inputs: only q at r=0,1 and possibly q+1 at r≥2. Replace every leaf of the balanced q-host by a d-star to obtain d^i lifts of each old width-i subset, retaining one selected leaf per original selected position. If r>0, attach the r extra leaves successively by adding a new binary root and singleton, preserving every lift. Hence F_i(m)≥d^i F_i(q), by P(i), whenever q>0. For q=0 the RHS is zero. Alternatively when r≥2 start from q+1 original leaves, replace one by an r-star, all others by d-stars. Every width-i subset has at least r d^(i−1) lifts; those avoiding the special leaf have d^i≥r d^(i−1). This yields F_i(m)≥r d^(i−1) F_i(q+1). Cloned hosts need not be even or strictly d-ary. For i=p or p+1, p≥2,d≥3, these factors are at least 6 for every sibling occurring in M_X. Consequently X(m)^(d−2) K_X(m) ≥ 6 W_{G_p}(m−1). This amplification will offset the different weights of mixed state choices in the carry argument.

## Noncarry

Take m=dq+r, 1≤r≤d−1. Across m−1,m,m+1, the within-child polynomial has linear values L−B,L,L+B, with A=Y(q), B=Y(q+1)−Y(q), L=dA+rB. Denote the crossing polynomials C_−,C,C_+ and each coefficient C_v etc. by its target width v=j or j+1. Their coefficientwise determinant K_C is nonnegative. To see this let P=X_p(q,z), D=X_p(q+1,z) and H=P^(d−r−1)D^(r−1) with coefficients h_s. The crossing values C_−,C,C_+ are the values at (P,P),(P,D),(D,D) of the symmetric bilinear form with output [z^b]+t[z^(b+1)] applied to H times its two input linear polynomials. Its diagonal entries are h_b+t h_(b+1) and h_(b−2)+t h_(b−1), its offdiagonal h_(b−1)+t h_b. The negative determinant is coefficientwise nonnegative by log-concavity of h (real-rooted H) and interval support; its middle coefficient is h_b h_(b−1)−h_(b+1)h_(b−2). Multiply this negative determinant by the square of the two input coefficient vectors' determinant to get K_C. At b=d−1, the projection to degree d is the all-large assignment for the next divisible target. Vanishing H makes all crossing values zero.

For u,v independently chosen from {j,j+1}, the mixed correction between the within coefficient for u and crossing coefficient for v is
L_u(2C_v−C_{v,−}−C_{v,+}) + B_u(C_{v,+}−C_{v,−}).
If q≤u−2 its within coefficients vanish. For q≥u−1 all crossing cell factors needed are positive under the stated p,d ranges. Put R=C_{v,+}/C_v≥1. Individual crossing log-concavity gives C_{v,−}≤C_v/R. Since L_u≥B_u, the correction is bounded below by C_v[(R−1/R)B_u−(R+1/R−2)L_u]. Thus B_u/L_u≥(R−1)/(R+1) suffices. At q=u−1, L_u=rB_u and deletion gives (R−1)/(R+1)≤zeta/(2q+2−zeta) with zeta=ceil(v/d). This is ≤1/r since (r+1)zeta≤d(p+1)≤2u. At q≥u, cloning gives B_u/L_u≥u/(dq+ru). If r≤d−2 use the same deletion estimate. Sufficiency requires q(2u−d zeta)≥((r+1)zeta−2)u; since q≥u and 2u+2≥(d+r+1)zeta by p≥2d−3, this holds. If r=d−1 a better estimate is available: m+1 has all d child capacities q+1. Among the weighted assignments there, the proportion with a specified child target width i equals its multiplicity divided by d. Thus 1/R is precisely the weighted average of F_i(q)/F_i(q+1). Deletion gives 1/R≥1−v/[d(q+1)], hence (R−1)/(R+1)≤v/[2d(q+1)−v]. This is at most u/[dq+(d−1)u] because q(2u−v)≥u(v−2) for q≥u,v≤u+1. All corrections are nonnegative and K_Y(m)≥B². Since W_{G_j}(m−1)=M_Y(m) B², the claim follows.

## Carry

Take m=dq. Use T(U)=[z^b]U+t[z^(b+1)]U and X=X_p(q,z). Put Z=T(X^d), A=Y(q,t). Let D_±=T(X^(d−1) Δ_± X_p(q)), B_±=Δ_±Y(q) denote crossing and within increments. The balanced count at m is Z+dA, with adjacent increments D_±+B_±. Set W_A=B_+−B_− and W_C=D_+−D_−. The crossing-only determinant is K_C=D_−D_+−Z W_C. It is a nonnegative polynomial satisfying
K_C ≥ ((d−1)/d) Z T(X^(d−2) K_{X_p}(q)).
The following proves the coefficientwise comparison. Temporarily assume f=F_p(q),g=F_(p+1)(q) positive. For each index b_i∈{b,b+1}, the all-equal-child crossing weight is Z_i=binom(d,b_i) f^(d−b_i)g^b_i. Conditional on b_i, assign the large child state 1 to a uniformly random b_i-subset of d slots. A fixed slot has success probability b_i/d. K_C, expanded using α² K_00+αβ K_01+β² K_11 where α=T(X^(d−1)), β=T(zX^(d−1)), weights the nonnegative entries K_00, K_01/2, K_11 (K_01 denotes the coefficient of z in K_X). In a coefficient involving b_i and b_l, its weight for an ordered state pair is Z_i Z_l divided by the corresponding f, g values and multiplied by probabilities from two independent slot draws, one in each of the two profiles. For Z T(X^(d−2)K_X), replace the independent draws with two distinct slots drawn in one profile; for mixed t coefficient average both choices of profile. After symmetrizing (i,l) and the ordered states, the probability comparisons reduce to, with a=b_i,b'=b_l:
* state 11: 2ab' ≥ a(a−1)+b'(b'−1) because (a−b')²≤a+b' (their difference is at most 1).
* state 00: the same using d−a,d−b'.
* mixed state: a(d−b')+b'(d−a) ≥ a(d−a)+b'(d−b'), since the difference is (a−b')².
The denominators are d² vs d(d−1); the factor (d−1)/d follows. This is an inequality of the explicit monomial coefficients of K_00, K_01, K_11 in homogeneous polynomials of f,g, so it extends to f=0 or g=0 by continuity of these coefficients (keep the K entries fixed). By the lower-column amplification, K_C≥ 6(d−1)/d ⋅ Z W_A ≥4 Z W_A.

Expanding the full determinant gives
K_Y(m)=K_C−Z W_A + B_−B_+−dA W_A + B_−D_+ + B_+ D_−−dA W_C.
The last three terms sum to a coefficientwise nonnegative polynomial. Indeed for any u∈{j,j+1}, and child width l∈{p,p+1} with g_l=F_l(q), denote its increments by b_±. For each pair of target choices a crossed projection coefficient T(X^(d−1) etc.) contributes a nonnegative factor multiplying
B_{u,−} b_+ + B_{u,+} b_− − d A_u W_l(q−1).
When A_u=0 it is nonnegative. Else q≥u, g_l>0 and lower K_l≥0 gives W_l≤b_+b_−/g_l. If either increment vanishes this suffices; otherwise clone/deletion bounds give
(g_l/A_u)(B_{u,−}/b_−+B_{u,+}/b_+) ≥ (u/l)[q/(q+u−1)+(q+1−l)/q] ≥ ((3/2)u−(l−1))/l ≥ d,
using u≥dp, l≤p+1 and (d/2−1)p≥d.

Moreover Z≥d! A coefficientwise: each successful even pattern decomposes canonically into d disjoint matching branch subsets. Ordering by child types and permuting among equal-size children injects each copy into (d−b)! b! distinct ordered products for a fixed assignment. Multiplying by binom(d,b) gives the inequality, also valid at b+1. It follows that K_Y(m)≥B_−B_+ + A W_A. In the carry M_Y=A^(d−2). Host induction using Y(q)^(d−2) K_Y(q)≥2 W_{G_j}(q−1), and K_Y(q)=B_−B_+−A W_A≤B_−B_+, suffices to pay for W_{G_j}(m−1)=W_{G_j}(q−1)+A^(d−1)W_A. The auxiliary host-induction estimate follows from M_Y K_Y≥W_{G_j} and Y(m)^(d−2)≥2 M_Y(m) coefficientwise, since every base with positive exponent is ≤Y(m)/2 as in perfect.md. This closes the local induction; it does not address the strong unequal-host transfer needed for mixed root partitions.

## S2/perfect.md d2c582637ce626591c48eb430c3b0e46eac87737a407bd5c5a3f42fd9aff0afa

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

## S2/star-seeds.md da8434bfe69882a8f53f1e38b706d6b71b34910d99253d46a22f7e747e47cb15

# All star seeds propagate to every multiplicative depth

**Proposed all-host partial theorem.** For every d≥2, 1≤p≤d, h≥0 and n≥p d^h, E_n attains the largest number of leaf-induced copies of E_(p d^h) among all n-leaf bounded-degree d-ary hosts. The maximizer may be nonunique. This extends the perfect-tree and seed-2 families. The binary case is the prior CSW result; hence fix d≥3. The star theorem for p≤d is established in C/star-proof.md, and the pure-target lift and its scalar curvature invariants are in S2/perfect.md. The coordinator separately checked the seed p=2 in coordinator/seed-two.md. The following derivation of all remaining seeds and the small-p capacity estimate is AI work by S2. The user chose the research target and the root-partition direction.

For 3≤p≤d, put f=F_p and let U,W,K,M be as in S2/perfect.md. We establish for all m≥1 the three inequalities K_p(m)≥0, M_p(m)K_p(m)≥W_(dp)(m−1), and f(m)^(d−2) K_p(m)≥2W_(dp)(m−1). The latter follows from the first two by the same within-root multiplicity argument showing f(m)^(d−2)≥2M_p(m). We prove the first two simultaneously by strong induction on m, using the just-stated third bound at smaller hosts.

Write m=dq+r, 0≤r<d. The star crossing is C=e_p(v_1,…,v_d) on balanced child sizes v_i=q or q+1. In the noncarry case 1≤r<d its three successive within terms are L−B,L,L+B where A=f(q), B=f(q+1)−f(q), L=dA+rB. Its crossing values are C_−,C,C_+ with C²≥C_−C_+. One proof of the latter is the changing-child Newton determinant: with e_i the elementary symmetric coefficients on the other d−2 sibling weights, crossing on two distinguished linear inputs is e_p+e_(p−1)(x+y)+e_(p−2)xy. The determinant comparison is e_(p−1)^2−e_p e_(p−2)≥0 by Newton's inequalities. It applies when q=0 as well.

If q≤p−2 then A=B=0 and only the nonnegative crossing determinant contributes. Otherwise q≥p−1≥2, all relevant factors are positive and write R=C_+/C≥1. Conditioning on the size-p subset of child slots with probability proportional to their product, a particular minimum-weight child has inclusion probability ≤p/d. Indeed swapping any other child with that minimum only reduces the weight of the selection that contains exactly the larger one; therefore each other marginal is at least the minimum's, and their sum is p. Increasing the minimum capacity from q to q+1 gives R≤1+p/(dq). Hence (R−1)/(R+1)≤p/(2dq+p).

At q=p−1, A=0 and B=1, so B/L=1/r≥p/(2dq+p). At q≥p, clone one leaf and apply the known all-host extremality at p to obtain B/A≥p/q, hence B/L≥p/(dq+rp)≥p/(2dq+p) since dq≥(r−1)p. The mixed correction in K_p is L(2C−C_−−C_+)+B(C_+−C_−). Since C_−≤C/R and L≥B≥0, it is at least C[(R−1/R)B−(R+1/R−2)L]≥0. Thus K_p(m)≥B²; the exact second difference at target dp is M_p(m)B², as in perfect.md.

At a carry m=dq, q≥1. The crossing central value and its two adjacent increments are C=binom(d,p)q^p and b=binom(d−1,p−1)q^(p−1), because one input leaf count varies linearly on either side. Put A=f(q), B_−=f(q)−f(q−1), B_+=f(q+1)−f(q), W=B_+−B_−. The central determinant equals

K_p(m)=B_−B_+ + b(B_−+B_+) + b² − (dA+C)W.

One has W_p(q−1)≤binom(d−2,p−2)ceil(q/d)^(p−2). At a noncarry q it is exactly e_(p−2) on the d−2 fixed child capacities, while the within change cancels. At a carry q=dv the crossing second difference is zero because only one scalar input varies, and W_p(q−1)=W_p(v−1); iterate, using monotonicity of the upper bound. For q≥2, ceil(q/d)≤q/2 at d≥3 (direct for q=2,3 and the elementary ceiling bound thereafter). Therefore

b²/C=[p(d−1)/(d(p−1))] binom(d−2,p−2) q^(p−2) ≥2W.

Here p≤d ensures the prefactor is ≥1 and p≥3 supplies the factor two. Also A≤q^p/p!, hence (d+1)A≤C since (d)_p≥d+1. For q=1, W=F_p(2)=0. Consequently in every case b²≥[C+(d+1)A]W and K_p(m)≥B_−B_++A W≥0. Multiplication by M_p(m)=A^(d−2), followed by the smaller-host bound A^(d−2)K_p(q)≥2W_(dp)(q−1) and K_p(q)≤B_−B_+, yields
M_p(m)K_p(m)≥W_(dp)(q−1)+A^(d−1)W=W_(dp)(m−1).
No division by A is used at the support boundary. This completes the seed proof.

It remains to justify the first homogeneous lift when p<d. The d=3 argument in perfect.md already applies to p≥2. At d≥4,p≥2, in its remaining comparable range x≥dp and s>x−p−x/[(d−1)p]. For all such x,

x−p−x/[(d−1)p] ≥ 2x/d+1−2/d ≥ 2ceil(x/d)−1.

For the first inequality the difference of the slopes is positive at d≥4,p≥2. At x=dp the required (d−3)p−d/(d−1)≥1−2/d holds at d=4,p=2 (2/3≥1/2); for d≥5 its left-hand side is at least 4−5/4 and the right is less than one. The second bound uses ceil(x/d)≤x/d+1−1/d. It follows that s≥2ceil(x/d). This is precisely the capacity estimate needed to pay the within-child loss in the d≥4 part of perfect.md, so no lower bound p≥d is needed. That argument also covers degenerate padded branches, compares alternative partitions or balances them until termination, and inducts within the full bounded-degree host class.

Starting from each extremal p≤d with its verified curvature, obtain P(dp), inherit the curvature at dp, and repeat. Width p=1 uses the perfect-power proof and p=2 its seed-two extension. This proves the stated family subject to review of the cited prior arguments; it gives no inference for other target widths.

## S2/tp-all.md b91641197fa2cf65c0be56195671188d4c7dc7a1145953cf077041c6d62de2ea

# Conditional total positivity in adjacent host and target sizes

**Claim.** Fix d≥3 and J≥1. Assume finite extremality of the even targets of widths 1 through J+1 against all d-ary hosts at every leaf count. Write f_i(n)=c(E_i,E_n) and f_0(n)=1. Then the ratios f_{i+1}(n)/f_i(n) are nondecreasing on n≥i for every 1≤i≤J. More precisely, for n≥i+1 set

R_i(n)=n ( f_{i+1}(n+1)/f_{i+1}(n) − f_i(n+1)/f_i(n) ).

Then R_i(n)≥0, and R_i(n)≥2^(−i) whenever n≥di−1. Only smaller targets than the primary three-cell-root target are used when applying this to the nine-cell comparison. This is a conditional structural lemma, not a proof of any of its finite-extremality hypotheses. The attribution is to the structural AI research worker, following the user's decision to investigate higher-arity regrouping and the coordinator's clone/delete reduction.

The support on n≥i is positive by nesting and f_i(i)=1. At n=i the upper width vanishes, giving the claimed initial ratio order. For i=1 we have f_1(n)=n and f_2(n)=n(n−1)/2, so R_1(n)=(n+1)/(n−1)≥1. Define R_0(n)=1 when n≥1. Throughout j denotes the next width i to prove. The clone/delete inequalities at widths j,j+1 give R_j(n)≥(n+1−j²)/(n+1−j)≥1/2 whenever n≥2j². Hence it suffices to consider j≥2 and j+1≤n<2j².

## Factorized crossing score

Write j=dp+b and n=dq+r with b,r in {0,…,d−1}. The two neighboring widths j,j+1 have balanced crossing contributions C_b,C_{b+1}, the coefficients of the product of d linear forms (f_p(a)+z f_{p+1}(a)) over the child sizes a=q,q+1. The top root score for each width adds the within contribution L (the sum of its counts at the child sizes). For p=0 we use f_0=1. This formula holds for j≥2, including stars and b=d−1. At n+1 a single child q grows to q+1, while the other d−1 capacities remain fixed.

When q=p, n≥j+1 gives r≥b+1. No within terms intervene (q+1≤j−1 for p≥1,d≥3 except j=3,p=1, where equality holds; if p=0 every child is zero or one). If u=f_p(p+1), the coefficient C_v at any r≥v equals binom(r,v)u^(r−v). Thus C_v(n+1)/C_v(n)=u(r+1)/(r+1−v), also when r=d−1. The difference at v=b+1 and b is positive. Here n<dj−1 for j≥2: n≤d(p+1)−1 and p+1<j, except the harmless case p=0,j=2 where the inequality is strict as well. The case q<p is precluded by n≥j+1.

Let q≥p+1. By induction on width the ratio w=f_{p+1}/f_p is nondecreasing. At p=0 this reads w(a)=a. Define ρ=w(q+1)/w(q)≥1. In a crossing allocation with v high marks, distribute probability proportionally to the product of the w(capacities) of its high slots. Let P_v be the probability that the particular child q which grows has a high mark. Then

C_v(n+1)/C_v(n)=(1−P_v) f_p(q+1)/f_p(q) + P_v f_{p+1}(q+1)/f_{p+1}(q).

Consequently the crossing-only relative growth difference, multiplied by n, is (n/q) R_p(q) (P_{b+1}−P_b). The marked-slot probabilities are nondecreasing, and P_{b+1}−P_b≥1/(dρ). Here are the details. Normalize weights by w(q), so the changing slot has weight 1 and siblings have d−1 weights in [1,ρ]. Write e_v for their elementary symmetric functions, extended by zero outside 0,…,d−1. Then P_v=e_{v−1}/(e_{v−1}+e_v). Its successive difference has numerator e_v²−e_{v−1}e_{v+1}, at least e_v² d/[(v+1)(d−v)] by Newton's inequalities. At the two ends v=0,d−1 the same lower bound directly gives e_v². Counting additions of one as-yet-unmarked sibling gives e_{v−1}/e_v≤v/(d−v) and e_{v+1}/e_v≤ρ(d−1−v)/(v+1). The denominator divided by e_v² is at most [d/(d−v)][ρ(d−v)/(v+1)]. This proves P_{v+1}−P_v≥1/[ρ(d−v)]≥1/(dρ). Since n/q≥d, the normalized pure-cross gap is at least R_p(q)/ρ.

If q≤j−2, all within terms vanish for n and n+1 and j,j+1. The inductive weak inequality suffices. In this case n≤d(j−1)−1<dj−1, so no strong reserve is required.

## Exponential control of within contributions

Suppose q≥j−1. Then q≥dp−1 and the inductive strong bound is available at q (also R_0=1). Except the finitely verified d=3,p=1 cases, the upper growth of each child width p or p+1 at q is at most 2: deletion gives f_i(q+1)/f_i(q)≤(q+1)/(q+1−i), and q≥2p+1 for p≥1 except d=3,p=1 and d=3,p=2 where q≥5 still suffices. At p=0 it is 1 or (q+1)/q≤2. Monotonicity of f_p gives ρ≤2. Each C_v(n+1)/C_v(n) is at most 2. Thus crossing-only growth contributes at least 2^(−p)/2 to R_j(n).

If at n and n+1 the within-to-cross ratios for j and j+1 are all ≤ε, replacing the two normalized crossing growth rates by their full counterparts loses at most 4ε in their difference, hence 4nε in R_j(n). Indeed each f is C(1+η), 0≤η≤ε, and a ratio between consecutive n changes by at most ε times the old C-growth rate. We next bound these four η with a common ε.

**Star widths.** If j<d, both targets are stars. For t∈{j,j+1}, f_t(u)≤u^t/t! by counting all subsets. Its crossing is at least binom(d,t)q^t. Therefore η≤ d ((q+1)/q)^t /(d)_t ≤ 8d/(d)_j where (d)_j=d(d−1)…(d−j+1). This uses q≥j−1 and (1+1/(j−1))^(j+1)≤8 for j≥2, e.g. write j+1=(j−1)+2 and note the maximum 8 at j=2 by differentiation. Since d≥j+1, d/(d)_j≤1/j!. For j≥8 the loss 4nε≤64 j²/j!≤1/4. This proves R_j(n)≥1/4≥2^(−j). For j≤7, n<2j² and n≥d(j−1) imply d≤17; the exact finite certificate below handles the remaining cells.

**Full root widths.** For t=dl+c≥d put H_t(u)=f_l(u)^(d−c) f_{l+1}(u)^c and N_t=binom(d,c). Two inequalities, either of which can be used, are

f_t(u)≤N_t H_t(u)/d!, and f_t(u)≤N_t H_t(u)/(d^(t−d)−d) whenever d^(t−d)>d.

For the first, each successful width-t subset decomposes uniquely into the d disjoint nonempty subsets corresponding to its top branches. Ordering them in every possible way gives d! ordered tuples. The total number of ordered choices of subsets of the prescribed sizes which individually induce the smaller patterns is N_t H_t(u), allowing arbitrary overlaps. For the second, under the extremality hypotheses each of the two smaller profiles satisfies f_i(u)≥d^(i−1)f_i(a) for every balanced child size a of u. For a=floor(u/d), blow up all a leaves to d-stars and add any remaining leaves above this tree. For a=ceil(u/d)>floor(u/d), blow up a−1 leaves to d-stars and the remaining leaf to an (u mod d)-star, doing nothing at that leaf when the residue is one. Every successful set has at least d^(i−1) independent lifts. The zero-child case is immediate. Thus H_t(a)≤d^(d−t)H_t(u), the crossing C_t(u)≤N_t d^(d−t)H_t(u) by applying each componentwise smaller-profile bound, and strong induction on u in the root recurrence yields the claimed geometric-series bound. At u=1 the width t≥d≥3 vanishes.

For t=j,j+1 each corresponding grandchild pattern has size ≤p+1. At n and n+1 each crossing is at least N_t H_t(q) and its within portion at most d f_t(q+1). By deletion, H_t(q+1)/H_t(q)≤[(q+1)/(q−p)]^d≤16 if d≥4: at q≥dp−1 this is at most (1+2/(d−2))^d, which is decreasing in real d≥4 since log(1+x)<x. At d=3,p≥2 use (3p/(2p−1))^3≤8. Thus a single valid choice for all four within ratios is

ε=16d/max(d!, d^(j−d)−d).

It now suffices that 512 j² d 2^p ≤ max(d!, d^(j−d)−d), because n<2j², giving 4nε≤2^(−p)/4. The resulting R_j≥2^(−p)/4≥2^(−j) since j≥d≥3 and j−p≥2.

For d≥11 and d≤j<2d, p=1 and it suffices that d!≥4096d³; it holds at d=11 and increases relatively thereafter since (d+1)(d/(d+1))³>1. For d≥11, j≥2d, first at j=2d the condition follows from d^d≥16384d³ (true at 11, ratio increasing). Here d^(j−d)−d≥d^(j−d)/2, and increasing j by one multiplies j² 2^floor(j/d) by at most 2((2d+1)/(2d))²<d, so the condition persists. For 3≤d≤10 and j≥21, the eight direct integer inequalities 1024·21²·d·2^floor(21/d)≤d^(21−d) prove the start; increasing j multiplies the left-hand side by at most 2(22/21)²<d. Again d^(j−d)−d≥d^(j−d)/2. The exact checker covers d≤10 and j≤20.

## Finite certificate

For the finitely many parameter pairs remaining in the two bounds above, the only untreated host inputs satisfy max(j+1,d(j−1))≤n<2j². The program tp-all.py evaluates f_j(n), f_j(n+1), f_{j+1}(n), f_{j+1}(n+1) directly from the exact balanced recurrence, then checks 2^j n(f_j(n)f_{j+1}(n+1)−f_{j+1}(n)f_j(n+1))≥f_j(n)f_{j+1}(n) when n≥dj−1, and nonnegativity alone otherwise. Partitioned input/output tuples are stored in tp-all/. Empty intervals need no computation. Checks for the unnecessary stronger predicate on the whole supported range actually detect zeros, e.g. d=3,j=2,n=3, showing why the two assertions in the invariant must be distinct. Earlier ternary-only verification is in tp-ratio/. The source recurrence backend is adapted from the coordinator's mixed/local.py, and the specific invariant and analytical inheritance are S2's work.

The complete tp-all/ run passed on 35,972 host-width-arity cells in 1,521 guarded jobs. There were zero negative reserves and no exhausted final jobs. The ternary-only precursor checked 5,510 cells in 231 jobs, including additional small-host weak comparisons. To reproduce a cell batch, invoke python3 execute.py runs/dary/S2/tp-all.py --steps 2000000 --seconds 30 with its stored .in file as standard input; exact stdout must equal the companion .json. All four numbers in each input are d,j,lo,hi and a successful output appends the number of checks.

## S2/strip-all.md 6c88d9a91616577c569ca8c540d6808114435635ad29ca78a2f32b1a15c0ecc4

# A linear host cutoff for each deletion deficit, simultaneously in every arity

**Theorem.** For each integer t≥1, if finite extremality fails at any d and any n−k≤t, it fails at a triple with d≤t+1, n≤5t and n−k≤t. Conversely a failure in that finite box is a failure in the original conjecture. Thus one finite search decides the full deletion strip in all arities and all target and host sizes. This statement leaves unbounded t unresolved. At fixed d≥3 another valid host cutoff is d·max(1,ceil(2t/(d−2)))+t.

The structural AI worker derived the uniform capacity profile and the explicit pair of two- and three-leaf counts below, following the coordinator's prior ternary strip localization. The user's research direction explicitly prioritized uniform reductions. The proof invokes the previously recorded B2/strong.md pure-lift argument, frontier/theorem.md strip bridge, the sharper ternary frontier/localization.md for the final constant, and coordinator/bridge.md for d≥t+2.

## A capacity range on which strong coefficientwise comparison always holds

Put C_d(j)=ceil(d(j+1)/2), j≥1. For V_j(n)=F_j(n)+z F_{j+1}(n), the entries are nondecreasing and the coefficient ratios are ordered in n (allowing zeros by cross-multiplication) up to C_d(j). For every 0≤s≤x−2 with x≤C_d(j), all coefficients of V_j(x−1)V_j(s+1)−V_j(x)V_j(s) are nonnegative.

The claim at j≥3 follows by induction. In that capacity range all balanced child sizes are ≤j−1, since C_d(j)≤d(j−1) for j≥3. This makes both j and j+1 columns pure crossing coefficients: there are no whole-target contained copies. For p=floor(j/d), the child capacities are ≤ceil(C_d(j)/d)≤C_d(p) if p≥1, by j+1≤d(p+1) and the integrality of d. At p=0 there is no domain limit on the elementary pair (1,n). Apply the coefficient-minor and changing-child pure-lift proof to this smaller ordered-Ratio, strong pair; formally it may be extended constantly beyond its certified domain as in frontier/theorem.md. This proves strong comparisons and the ratio order for the lifted pair on the required range. Both residues at either end, including b=d−1, use consecutive coefficients of the same polynomial.

For j=1 the pair is f(n)=n and g(n)=binom(n,2). Their scalar adjacent determinants are nonnegative, as is their ratio order. For m≥1, K_f(m)=1, K_mixed(m)=m−1, so f(m)K_mixed(m)−g(m)K_f(m)=binom(m,2)≥0. The mixed telescoping argument below proves the strong comparison here as well (at s=0 both lower counts vanish).

For j=2 write f(n)=binom(n,2), g(n)=F_3(n). For 0≤n≤C_d(2) we have

g(n)=binom(n,3)−max(n−d,0)·(n−2).

When n≤d all three-leaf subsets make stars; for d<n≤ceil(3d/2)≤2d, root children have one or two leaves. A forbidden triple contains both leaves of exactly one of the n−d pairs in doubled slots, with n−2 possibilities for its third leaf. There is no all-in-one-child triple. Put
K_f=f(m)^2−f(m−1)f(m+1), K_g=g(m)^2−g(m−1)g(m+1) and
K_mixed=2f(m)g(m)−f(m−1)g(m+1)−g(m−1)f(m+1).

At all m in 2,…,C_d(2)−1, the four integers K_f, K_g, f(m)K_mixed−g(m)K_f, and f(m)g(m+1)−g(m)f(m+1) are nonnegative. The fixed symbolic certificate star23-symbolic.py proves this for every d at once. Its three parameterizations use unrestricted nonnegative integers u,v:

* If m<d, set m=2+u, d=m+1+v.
* If m=d, set m=d=3+u.
* If m>d, set r=1+u, d=2r+1+v, m=d+r. The inequality m<C_d(2) is equivalent to d≥2r+1.

In each case every formula above is a polynomial of degree at most seven in u,v: all choices of which endpoint uses the truncated linear term are fixed in the given half-plane. For each of the twelve polynomials the program reports its nonzero coefficients in the basis binom(u,i)binom(v,j). They are exactly its iterated forward differences at (0,0), obtained by differencing values on 0,…,8 in each variable. All coefficients are nonnegative; finite-degree Newton interpolation proves the claimed integer inequalities on the entire orthant. The twelve complete coefficient arrays and inputs are in star23-symbolic/. This certificate has no dependence on the arity or deletion bound.

For completeness, the local inequalities imply the strong ones by the following identity. Write f_t=f(t), g_t=g(t), w_t=g_t/f_t on the support of f. For 0≤s≤x−2, s in that support, the mixed coefficient D=g_{x−1}f_{s+1}+f_{x−1}g_{s+1}−g_x f_s−f_x g_s satisfies

D/(f_s f_{x−1})=Σ_{t=s}^{x−2} [K_mixed(t+1)+(w_s+w_{x−1}−w_t−w_{t+1})K_f(t+1)]/(f_t f_{t+1}).

To verify, write a_t=f_{t+1}/f_t, note K_f(t+1)/(f_t f_{t+1})=a_t−a_{t+1}, and expand K_mixed(t+1)/(f_t f_{t+1})=2a_t w_{t+1}−a_{t+1}(w_t+w_{t+2}). Substitution telescopes to (w_{x−1}+w_{s+1})a_s−(w_x+w_s)a_{x−1}. The local domination K_mixed(t+1)≥w_{t+1}K_f(t+1), the determinant sign K_f≥0 and ratio order w_t≤w_{x−1} show each summand is nonnegative. For s outside f's support both f_s and g_s vanish and the comparison is direct. Scalar strong comparisons follow from scalar adjacent determinants by decreasing successive ratios on the positive support (zero endpoints direct). At j=2, g vanishes up to n=2 and f up to n=1, so the edge cases m=0,1 omitted by the certificate are immediate for TP2 and the scalar comparisons.

## Applying the finite-box strip bridge

At given d,t choose Q=max(1,ceil(2t/(d−2))). Then (d−1)Q>t. At every terminal q∈[Q,dQ−1], q+1+t≤ceil(d(q+1)/2)=C_d(q), since t≤(d−2)Q/2. The hypothesis on the terminal capacities in frontier/theorem.md is therefore automatic. That proof, or its strip-specific form in frontier/localization.md, now gives equivalence between all-host extremality on the entire deletion strip and on the same strip with n≤dQ+t. In particular the only supplied finite input is the actual original target/host inequality on that bounded domain, independent of any global extremality premise.

For the absolute bound, d=2 is known and d≥t+2 is covered by the established strip n−k≤d−2. At d=3 the independently checked sharper cutoff is n≤3ceil(2t/3)+t≤5t for t≥1. For 4≤d≤t+1, d·ceil(2t/(d−2))≤4t: at d=4 equality holds; at d=5 it follows from 5(2t+2)/3≤4t when t≥5, and direct arithmetic when t=4. At d=6 use 6ceil(t/2)≤3(t+1)≤4t since t≥5. At d≥7, use d·ceil(2t/(d−2))≤(14/5)t+d≤(19/5)t+1≤4t for t≥6. This proves the stated uniform bound.

All computations here use exact integer arithmetic through the archived executor with a limit of 30 seconds and two million interpreter instructions per input. Offline replays may omit --run-dir. The universal conclusion is a localization of possible counterexamples; no verification of the finite box for unrestricted t is claimed.

## S2/switch-three-nine.md a29ad9899c776e4d6b1a56734c96f6de1936e9e48279f895f0f21309036607bf

# Ternary cyclic transposition, three and nine occupied cells

Assume the candidate root has sorted child sizes a_1≤a_2≤a_3 padded by zeros, and each child is even. Give it three grandchild positions with leaf counts in a row of a 3×3 array. A child of size one can be represented by a single nonempty grandchild of size one, with its unary fork suppressed; this does not change induced trees. In row i the quotas are floor(a_i/3), with one extra in r_i=a_i mod 3 cells. Assign the r_i extras consecutively modulo 3, starting at column 0 in the first row and proceeding from the end of the previous row's extras. Transpose this array to form a genuine bounded-degree tree, suppressing empty and unary joins. The transposed root sizes are balanced. Within each column the grandchildren need not be even as a group, so the transposed tree must still be bounded by induction at its three strictly smaller root capacities. A unary transposed root can only occur at n≤1.

## Three cells, all k≥3

For k≥3 let h_1,h_2,h_3 be the three top child widths of E_k. For the three profiles A,B,C in the nine positions use F_{h_l}(c) where c is the cell capacity, including zero values. For any three 3-vectors let P(u,v,w)=Σ_σ u_{σ(1)}v_{σ(2)}w_{σ(3)}, where σ ranges over all six permutations. Let r(A) be its row-sum vector. Set

S(A,B,C)=P(r(A),r(B),r(C))+Σ_i P(A_i,B_i,C_i).

Its first term counts copies spread across three rows and confined to one cell in each. Its second term counts target copies contained in one row and spread across its three cells. These exhaust the three-occupied-cell subclass. Divide the sum by the factorials of multiplicities among h_1,h_2,h_3 to undo labeling. This common positive normalizer is identical after transposition.

**Finite certificate.** The difference S(Aᵀ,Bᵀ,Cᵀ)−S(A,B,C) is nonnegative whenever A,B,C are arbitrary nonnegative nondecreasing functions of the same capacity array. Decompose each profile into a nonnegative sum of indicator arrays (c≥t) over attained capacity levels t. The expression is trilinear and invariant under exchanging A,B,C. It suffices to check sorted multisets of three thresholds in each order type of the cyclic array. The quotient gaps floor(a_{i+1}/3)−floor(a_i/3) have only three order types 0,1,≥2 since a row spans at most two consecutive integers. Subtract the smallest quotient, replace each gap ≥2 by 2, and retain the residues with r_i≤r_{i+1} in a tied quotient block. This exhausts every attainable comparison/equality type; no host bound is imposed. switch3.py carries out these integer checks, its sw3-g1-g2.in and .json files give nine input batches and outputs. All 190 quotient-residue layouts have nonnegative differences. Within each output the fields are layout count, threshold triple count, strict positives, status. This argument requires only monotonicity of F_h, established by nesting even hosts. It requires no target extremality premise.

## Nine cells and normalized high-state weights

Suppose k≥9 so all top children have widths at least three. When a copy occupies all nine grandchild positions its three top children must each split into three grandchild patterns. Put q=floor(k/9) and h=k−9q. The widths of all nine grandchild patterns belong to {q,q+1}. The number of high widths in each top child is floor(h/3) or ceil(h/3), with h marks in total. This description is exact also when a top child has width divisible by three. Thus with a positive factor Π_cells F_q(c) removed, the nine-cell count is the sum of ∏_{marked cells} w(c) over all h-cell selections whose three row occupancies differ by at most one, for w=F_{q+1}/F_q. There is no extra target-label factor: the occupancy assignment uniquely specifies the nine cell widths. If some F_q(c)=0 both orientations have no nine-cell copy. The following results are conditional on w being nondecreasing on the positive-support capacities; an unconditional proof for general q is not supplied.

When h>4, first suppose all w are positive; factoring out Πw replaces h by 9−h and w by 1/w. Allow zeros by using w+ε, applying the established inequality, and taking ε to zero; equivalently use polynomial continuity. Consequently both nondecreasing and nonincreasing arbitrary nonnegative weights are needed for h≤4.

For h=0,1 the scores coincide. For h=2,3 the scores are respectively e_2 and e_3 of the vector of three row sums of weights, before and after transposition. For every one-sided capacity threshold, its number of marked rows per column differs by at most one: complete rows contribute equally and the intermediate rows with quotient t−1 occupy a consecutive run of cyclic high marks. Decreasing indicators follow by complement. Within a given sign of monotonicity, the row counts of every threshold are ordered in the same row order. Hence the old row-sum vector majorizes the column-sum vector: for every l, the sum of the largest l column sums is at most the sum over increments times the largest l column counts of each threshold, then at most the corresponding sum of the largest l row counts, and those row sums use one common set of rows. For each threshold the balanced integral column sums are majorized by all row totals of equal sum. For three nonnegative numbers e_2 and e_3 are Schur-concave, directly by transferring amount from maximum to minimum while leaving the third coordinate fixed. This proves h=2,3 (and 6,7 by complement).

For h=4 a second finite certificate handles both directions of monotonicity. Treat the common weight w as a nonnegative sum of one-sided threshold indicators, using increments x_t=(next weight)−(previous weight) in increasing-weight order. For a given 4-mark set its product ∏w(c_i) is homogeneous of degree four in those increments. For a threshold multiset with four distinguishable occurrences, the number of valid assignments to the four marked positions is the product over j=0,1,2,3 of max(0,E_j−j), where E_j counts eligible positions for the j-th most restrictive threshold. This follows by choosing the position in that order; earlier choices are all eligible because the threshold sets are nested. The product is the polynomial coefficient multiplied by the factorial of the multiplicity of each distinct threshold. These factors are positive and independent of orientation. switch9.py records the signed multiplicity of the sorted capacities of each four-mark set, positive for column-balanced and negative for row-balanced selections, and applies the preceding coefficient formula. The 144 input-output batches in sw9/ cover the same 190 layouts and both signs of monotonicity. Their fields are number of tested layouts (380 total), threshold multisets (13,728), strict positive coefficients (9,828). No negative coefficients occurred. Thus transposition weakly improves the full nine-cell score for h=4 and 5 as well, under the stated TP2 hypothesis.

Positive-support TP2 for consecutive widths does follow from extremality at both widths for host size n≥q²−1: cloning gives F_{q+1}(n+1)/F_{q+1}(n)≥1+(q+1)/n, deletion gives F_q(n+1)/F_q(n)≤1+q/(n+1−q), and the first lower bound is at least the second upper bound exactly when n≥q²−1. At n=q the upper width count vanishes. This leaves finitely many comparisons for every fixed width, but unboundedly many widths. For q=1,2 the TP2 condition is unconditional given the already established finite extremality for sizes 1,2,3, since only the trivial support boundary can precede that explicit threshold. The three- and nine-cell conclusions do not settle switches in five or seven cells.

Three-cell totals are 3,719 threshold triples and 2,371 strict positives. The live commands were python3 execute.py runs/dary/S2/{switch3.py,switch9.py} --run-dir runs/dary --steps 2000000 --seconds 30, one stored JSON input per call. For offline replay drop the live --run-dir argument. An oversized preliminary batch sw9-pilot.in exhausted its step budget and has no bearing on the 144 successful smaller batches. The switch calculations and proofs are AI contributions of S2, requested by the user after the initial CSW pipeline investigation; the general padded root-partition direction was suggested by the user.

## cutoffs/shift.md 76131ac1f4dcc8c4da53879776b3585eb6034fbcc0859e703e289840ab4bb78a

# A shifted bound on every parent curvature

The coordinator sought a numerical upper bound that retains the leading constant of the effective proof without its exponentially inflated polynomial remainder. With smaller target widths assumed extremal on all hosts as in a target induction, for fixed d≥3 and each j≥2 we obtain
    W_j(t) ≤ a_j L_j (t+j)^(j−2),   t≥0.
Here W=Δ²F and a,L,w are as in coordinator/eventual.md. Only extremality of the actual smaller widths appearing in the induction is used in the increment envelope; the same-column comparison is an induction on the numeric host argument t.

For j≤d, an off-carry W on t=dq+r, r≤d−2, is the elementary symmetric polynomial e_{j−2} in the remaining d−2 sibling capacities after two increments. Its value is bounded by binom(d−2,j−2)(q+r/(d−2))^(j−2) by Maclaurin, including the zero-order case j=2. Since dr≤(d−2)(r+2), the mean is at most (t+2)/d. Matching the leading coefficient gives binom(d−2,j−2)/d^(j−2)=a_j L_j for j≥3 (two-slot differencing). At a carry for j≥3 the crossing second derivative is zero, so W_j(t)=W_j(q); use the smaller host. For j=2 use W_2(t)=1 exactly in all rows: the off-carry formula for stars agrees and the carry equality with a base at t=0 also holds. The harmless t=0 singularity of the host recurrence can be handled directly, W_2(0)=1 and W_j(0)=0 at j>2.

For j>d, write j=dp+b and let i run over the d widths p,p+1 with multiplicity. Away from a carry the off-carry estimate in E2/EFFECTIVE.md gives W_j(t)≤a_j L_j(t+d)^(j−2), sufficient as j≥d. At a carry t=dq+d−1, a factor with W_i(q) can be bounded by a_i L_i(q+i)^(i−2) using induction on i; widths ≤1 have zero second derivative. The other factors use F_l(q+1)≤a_l(q+1)^l. Both scales are ≤(t+j)/d since d ceil(j/d)−(d−1)≤j. Hence the crossing contribution, divided by a_j L_j(t+j)^(j−2), is at most
    Z=d Σ_i L_i/(j²−w(j)).
The inherited W_j(q) vanishes when q+2<j. Otherwise (q+j)/(t+j)≤2/(d+1) because q≥j−2. It suffices to show (2/(d+1))^(j−2)≤1−Z.

Put D_i=i²−L_i and z=ceil(j/d). The identity dΣ_i i²=j²+(d−1)w(j) gives 1−Z=d(Σ_i D_i−w(j))/(j²−w(j)). As in eventual.md, Σ_i w(i)≥w(j), and the largest-width summand contributes at least d^(1−z)z(z−1) beyond this, since w(i)≤i. Thus 1−Z≥(1−1/z)d^(−z)≥1/(2d^z). For d≥5 and j=d+1, (2/(d+1))^(d−1)≤1/(2d²): it holds at d=5, and (d+1)²(2/(d+2))^d divided by d²(2/(d+1))^(d−1) is at most ((d+1)/d)²·2/(d+2)<1. For each block of d consecutive j beginning at d+1 the strongest test is its first j; from one block start to the next the ratio multiplies by d(2/(d+1))^d≤1. For d=3 and d=4 one can use the coarse bound for all j≥10 and j≥9 respectively, checking the first d residues, then multiplying by d(2/(d+1))^d on subsequent blocks. For remaining j=d+1,...,9 (d=3) and d+1,...,8 (d=4), check (2/(d+1))^(j−2)≤1−Z directly as a rational inequality. See constants in shift-small.py. This closes the host induction.

This changes the executable column cutoff in E2/EFFECTIVE.md: for i=p,p+1,k one may take E_i=L_i(1+i/S)^(i−2) uniformly for t≥S. Remaining steps and assumptions are the same. The finite decision for every prescribed finite target cap is distinct from proving all target caps succeed.

## cutoffs/shift-small.py 1f12855859b8bc9cf2aeccfe26542b3bda6ec5694e6947f40328bfa60fdefc90

def wnum(i,d):
    return (i%d)*(d-i%d)

def solve(data):
    results=[]
    for d in [3,4]:
        last=9 if d==3 else 8
        for j in range(d+1,last+1):
            p,b=j//d,j%d
            z=(j+d-1)//d
            common=(d-1)*d**(z-1)
            sumL=0
            for i in [p]*(d-b)+[p+1]*b:
                sumL+=(i*i*(d-1)-wnum(i,d))*(d**(i-1)-1)*d**(z-i)
            den=(j*j*(d-1)-wnum(j,d))*d**(z-1)
            diff=(den-d*sumL)*(d+1)**(j-2)-den*2**(j-2)
            if diff<0:
                return {'failure':[d,j,diff]}
            results.append([d,j,diff])
        for j in range(last+1,last+1+d):
            z=(j+d-1)//d
            if 2*d**z*2**(j-2)>(d+1)**(j-2):
                return {'coarse_failure':[d,j]}
    return {'direct':results,'status':'pass'}

## cutoffs/growing-arity.md 44a66fb88205c7168ee8f330a78121f240a59f48386206e47d5631962b97beef

# A family in which the number of target leaves per root branch is unbounded
Derived by the coordinator using the shifted curvature estimate and the E2 ternary-block symmetrization. This gives a uniform infinite partial theorem with no arity-by-arity certificates, subject to independent review.

Let p≥2 be arbitrary. Put S=128(p+1)^3. For every d≥max(12,2(p+1),ceil(2(S+p)/(p−1))), every b=0,...,d−1, every n≥k=dp+b, and every rooted host T whose internal degrees lie between 2 and d, the even host E_n^d maximizes the copies of E_k^d. In particular k/d is unbounded across this family. The displayed sufficient arity is O(p²), so it reaches target widths of order d^(3/2) along a sequence of arities.

The child target widths i=p or p+1 are both stars, already known to be extremal for every host size. Thus the root reduction and the far alternative apply using their actual optimality, and induction on host size for the within copies at k. Set H=a_k(d^k−d) and let L_i,D_i=i²−L_i be as in eventual.md. For a positive crossing product, take s and x the smallest and largest capacities. After the far alternative, s≥p and x<R(s+p), with R=(p+1)/(p−1/(d−1))≤2. It remains to verify a nondecreasing transfer x→s at gap≥2. At s<S all capacities are smaller than 2(S+p)≤d(p−1). On that whole capacity interval each even host has largest child at most p−1. Consequently neither star target, of width p or p+1, can have a contained copy there. Its table equals the hierarchical count from B2/strong.md: the genuine star and the hierarchical root score both count the elementary symmetric polynomial of the balanced child capacities, picking one leaf in each occupied branch. The previously reviewed strong coefficientwise transfer for the pair of hierarchical columns applies throughout x,s,x−1,s+1. Multiplying by the remaining nonnegative branch factors covers every b. All within contributions at the moving positions vanish as x<dp≤k. This handles the small-s regime even when a host branch is larger than d and has nontrivial depth.


Suppose s≥S. Let t range from s to x−2. Set e=(1−(p+1)/S)^(p+1). Using star extremality, cloning/deletion and the effective bounds in E2/BLOCK_THEOREM.md give U_i(v)≥i a_i v^(i−1)e and F_i(v)≥a_i v^i e for v≥s, and F_i(v)≤a_i v^i for all v. Write E_i=L_i(1+i/S)^(i−2). The shifted estimate gives W_i(t)≤a_i E_i t^(i−2). For both child widths D_i≥w(i)=i(d−i)/(d−1)≥i/2 since d≥2(p+1). In the normalized symmetrized transfer kernel in E2/EFFECTIVE.md the limiting lower scalar coefficients i²−L_i are at least p/2, and the mixed coefficient (D_p+D_(p+1)−1)/2 is at least (p−1/2)/2.
Bernoulli gives e²≥1−2(p+1)²/S. For 0≤au≤1/2 we have (1+u)^a≤1/(1−au)≤1+2au by the binomial expansion (a nonnegative integer). Thus E_i≤L_i(1+2(p+1)²/S). Bounding i²,L_i,p(p+1) by (p+1)², the total reduction of each pure or symmetrized lower coefficient is at most 4(p+1)^4/S=(p+1)/32. After division by two in the mixed case the same bound applies. Therefore all normalized lower coefficients are at least p/4 (p≥2). The mixed expression as a function of u=t/s≥1 is u^(p−2)[p(p+1)e²(u²+u)−E_(p+1)u−E_p] and increases: 3p(p+1)e²>E_(p+1) by the same estimates (e²≥1−1/[64(p+1)], E_(p+1)≤(p+1)²(1+1/[64(p+1)])). The equal-width expression i² e² u−E_i is increasing too. Consequently at each t the entire crossing gain summand is ≥H(p/4)e^(d−2)s^(k−2)≥H(p/4)2^(2−d)s^(k−2).

On the other hand W_k(t)≤a_k L_k(t+k)^(k−2) by shift.md; the proof for this k uses only star widths p,p+1 and the same-column induction on the host. Since t/s≤2(1+p/S)<3, k/d<p+1, d≥12 and S≥4(p+1),
  W_k(t)/(H s^(k−2)) ≤ 2(p+1)² (3/d + (p+1)/S)^(k−2) ≤ 2(p+1)² 2^(2−k).
This is no larger than (p/4)2^(2−d), since 2^(k−d)≥2^(12(p−1))≥8(p+1)²/p for p≥2 (check p=2 and the successive factors). Hence the crossing increase covers all within losses. The far case either bounds the old score or also admits an inward move. Induction on host size and finite descent of the sum of squared branch sizes prove the stated all-host result.

## cutoffs/cutoff.py 018a7d2fbec5f7610575656a4171100cb06d3a1a97379e0e61da82a2ed8cb798

def rat(a,b):
    x,y=abs(a),abs(b)
    while y:
        x,y=y,x%y
    if b<0:
        x=-x
    return [a//x,b//x]

def mul(u,v):
    return rat(u[0]*v[0],u[1]*v[1])

def sub(u,v):
    return rat(u[0]*v[1]-v[0]*u[1],u[1]*v[1])

def smul(c,v):
    return rat(c*v[0],v[1])

def add(u,v):
    return rat(u[0]*v[1]+v[0]*u[1],u[1]*v[1])

def power(u,h):
    return rat(u[0]**h,u[1]**h)

def less(u,v):
    return u[0]*v[1]<v[0]*u[1]

def constant(d,j):
    scale=d**(j-1)
    b=j%d
    return rat((scale-1)*(j*j*(d-1)-b*(d-b)),scale*(d-1))

def envelope(d,i,s):
    return mul(constant(d,i),power(rat(s+i,s),i-2))

def solve(data):
    d,k=data['d'],data['k']
    if d<3 or k<=2*d:
        return {'error':'requires d>=3 and k>2d'}
    p,b=k//d,k%d
    z=p+1 if b else p
    s=2*(p+1)
    for trial in range(data['doublings']):
        eta=power(rat(s-p-1,s),p+1)
        eta2=power(eta,2)
        lp=envelope(d,p,s)
        lh=envelope(d,p+1,s)
        choices=[]
        if d-b>=2:
            choices.append(sub(smul(p*p,eta2),lp))
        if b>=2:
            choices.append(sub(smul((p+1)*(p+1),eta2),lh))
        if b and d-b:
            raw=sub(smul(2*p*(p+1),eta2),add(lp,lh))
            choices.append(mul(rat(1,2),raw))
        c=choices[0]
        for value in choices:
            if less(value,c):
                c=value
        R=rat(z*(d-1),p*(d-1)-1)
        ray=mul(R,rat(s+p,s))
        parent=mul(mul(envelope(d,k,s),rat(1,d**k-d)),power(ray,k-2))
        cross=mul(c,power(eta,d-2))
        if (b==0 or less(lh,smul(3*p*(p+1),eta2))) and less(parent,cross):
            upper=(R[0]*(s-1+p)-1)//R[1]
            # when p<=minimum<S and x<R(minimum+p), one slot <=S-1, others <=upper
            return {'d':d,'k':k,'smallest_branch_cutoff':s,'max_unchecked_child':upper,'max_remainder_total':s-1+(d-1)*upper,'doublings':trial}
        s=2*s
    return {'incomplete':'doubling budget reached'}

## seeds/theorem.md c957fbd4bb7cc863f679f68412c509b019155ccfce49f8e642c14bd49a0edc46

# Finite tests for propagation along an infinite column family

Suppose d≥3, i≥2, Conjecture 1.1 holds for each target through i at every host size, and the curvature estimate in cutoffs/shift.md holds at i. These hypotheses are available in the fully verified initial ternary columns. The following terminating test determines whether the homogeneous curvature conditions of S2/perfect.md hold at the seed i. A failure of a test is a failure of that sufficient curvature condition. If the seed passes and i≥d, the source theorem holds at every target i d^a, a≥0, every host size and admissible shape.

Recall f=F_i, U=Δf, W=Δ²f. K(m)=U(m−1)U(m)−f(m)W(m−1). Put L=L_i, A=a_i and
    P(S)=i²(1−i/S)^(2i−2)−L(1+(i−1)/S)^(i−2).
For m≥S>i the lower envelope U_i(m−1)≥i A(m−i)^(i−1), also valid for U_i(m), the upper envelope f(m)≤A m^i, and the shifted W bound give K(m)≥A² m^(2i−2) P(S).

Take S by doubling until P(S) exceeds both
    i²(1/d+1/S)^(2i−2)
and
    d^(2−2i)[ (i²/2)(1+d/S)^(2i−2) + L(1+d(i−1)/S)^(i−2) ].
Termination follows since i²−L≥i² d^(1−i), and d^(i−1)≥3>3/2 with L≤i².
Test all m=1,...,S−1 for K(m)≥0, M_i(m)K(m)≥W_{di}(m−1) and f(m)^(d−2)K(m)≥2W_{di}(m−1) by the balanced recurrence. This is finite with exact entries.

For m≥S, K≥0 by the lower bound. At a noncarry m=dq+r, r>0, it suffices that K(m)≥U_i(q)^2 by the exact formula for W_{di}. The latter is ≤i² A² (q+1)^(2i−2), covered by the first test. At a carry m=dq the induction on m gives W_{di}(q−1)≤f(q)^(d−2)K(q)/2, and K(q)≤U(q−1)U(q)≤i² A²(q+1)^(2i−2). The exact carry formula bounds W_{di}(m−1) by f(q)^(d−2)[K(q)/2+ f(q)W_i(q−1)], with zero support cases requiring no division. The upper envelopes in the latter bracket at q=m/d give precisely the second test after division by A²m^(2i−2). In both cases f(m)^(d−2)≥2M_i(m) at supported cells as in S2/perfect.md, by the within-child portion of the recurrence and the sibling multiplicities. The implication also holds when M=0 since W_{di}=0 in that case and K≥0. This establishes the third bound for the next carry step. Thus there are no untested infinite tail obligations for the seed. For i<d the scalar-to-global multiplication step additionally needs a first multiplication proved separately or a direct comparable-capacity check.

For ternary targets with 1≤i≤12 the only additional primitive seeds beyond the families 3^h and 2·3^h are 4,5,7,8,10,11. The corresponding sufficient thresholds, from radius.py, are 512,1280,7168,16384,40960,45056. Reproduction and final coverage are listed in the evidence summary. The target-size closure relies on the prior column replays and mathematical reviews; it supplies no finite bound on the least significant nonzero base-3 digit position for a general target.

## seeds/results.md 095e781df3cd16970b04c23e5abc739a6266a55b053ae6f943df1eb483b0fb86

All 870 bounded jobs on the six primitive ternary seeds passed, checking every 1≤m<S independently for its three determinant inequalities. The six S values are 512, 1280, 7168, 16384, 40960, 45056 for i=4,5,7,8,10,11. Total 111,354 seed/host comparisons. Each archived packet contains input, stdout, stderr and exit status. The finite thresholds are computed in radius.py, and theorem.md covers the infinite tails. The proposed propagated all-host result is that every ternary k=m·3^h with 1≤m≤12, h≥0 is extremal. Independent review of this additional seed propagation is required. The complete partial proofs for base widths through twelve already passed mathematical review. The first independent factor absent from this family is 13.

## seeds/radius.py 1a609e0f20d1fb403ca0a314b528e439843767e18ce7fceece0770ba772a7be7

def rat(a,b):
    x,y=abs(a),abs(b)
    while y:
        x,y=y,x%y
    if b<0:
        x=-x
    return [a//x,b//x]

def mul(u,v):
    return rat(u[0]*v[0],u[1]*v[1])

def sub(u,v):
    return rat(u[0]*v[1]-v[0]*u[1],u[1]*v[1])

def smul(c,v):
    return rat(c*v[0],v[1])

def add(u,v):
    return rat(u[0]*v[1]+v[0]*u[1],u[1]*v[1])

def power(u,h):
    return rat(u[0]**h,u[1]**h)

def less(u,v):
    return u[0]*v[1]<v[0]*u[1]

def constant(d,j):
    scale=d**(j-1)
    b=j%d
    return rat((scale-1)*(j*j*(d-1)-b*(d-b)),scale*(d-1))

def envelope(d,i,s):
    return mul(constant(d,i),power(rat(s+i,s),i-2))

def solve(data):
    d,i=data["d"],data["p"]
    s=2*i
    L=constant(d,i)
    for a in range(30):
        margin=sub(smul(i*i,power(rat(s-i,s),2*i-2)),mul(L,power(rat(s+i-1,s),i-2)))
        noncarry=smul(i*i,power(rat(s+d,d*s),2*i-2))
        part1=mul(rat(i*i,2),power(rat(s+d,s),2*i-2))
        part2=mul(L,power(rat(s+d*(i-1),s),i-2))
        carry=mul(rat(1,d**(2*i-2)),add(part1,part2))
        if less(noncarry,margin) and less(carry,margin): return {"d":d,"p":i,"S":s}
        s=2*s
    return {"incomplete":True}

## seeds/check.py 1471488e919ee12e7f6f0a599fdbd97930540c8f8eaaf4053a783e94cff2e3b7

def value(d, n, k, memo):
    if k == 0:
        return 1
    if k > n:
        return 0
    if k == 1:
        return n
    if k == n:
        return 1
    key = (n,k)
    if key in memo:
        return memo[key]
    a = n // d
    r = n % d
    part = [a] * (d-r) + [a+1] * r
    ans = score(d,part,k,memo)
    memo[key] = ans
    return ans

def score(d,part,k,memo):
    if k == 1:
        return sum(part)
    m = k // d
    b = k % d
    within = 0
    coeff = [1] + [0]*b
    for x in part:
        within += value(d,x,k,memo)
        u = value(d,x,m,memo)
        v = value(d,x,m+1,memo) if b else 0
        for j in range(b,0,-1):
            coeff[j] = coeff[j]*u + coeff[j-1]*v
        coeff[0] = coeff[0]*u
    return within + coeff[b]

def solve(data):
    d,p,lo,hi=data["d"],data["p"],data["lo"],data["hi"]
    mem={}
    for m in range(lo,hi+1):
        v=value(d,m,p,mem)
        l=value(d,m-1,p,mem)
        h=value(d,m+1,p,mem)
        K=v*v-l*h
        a,b=m//d,m%d
        F=value(d,a,p,mem)
        if b:
            M=F**(d-b-1)*value(d,a+1,p,mem)**(b-1)
        else:
            M=F**(d-2)
        W=value(d,m+1,d*p,mem)-2*value(d,m,d*p,mem)+value(d,m-1,d*p,mem)
        if K<0 or M*K<W or v**(d-2)*K<2*W:
            return {"fail":[m,K,M,W,v],"lo":lo,"hi":hi}
    return {"d":d,"p":p,"lo":lo,"hi":hi,"ok":True}

## coordinator/growth.md f9c0830bc5b3ba07582725ae493c6a2b3673d28625ab5e882ec9d07863f054f5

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

## B2/strong.md a6639d286a0a8a4897a5def76b8d222072a3df02fbd180f472d18848f0c360b8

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

## frontier/localization.md 9250306231f284fdd7a4506140c284aaa304f7c3bb8933853eb5b08bfec0b494

# Linear localization of any counterexample in a ternary deletion strip

**Theorem.** Let t≥0 be an integer, Q=max(1,ceil(2t/3)), N=3Q+t. Finite extremality holds for every ternary host, every target k and 0≤n−k≤t if and only if it holds throughout that same strip with n≤N. Thus a failure anywhere in the strip forces one on at most 3ceil(2t/3)+t leaves for t≥1. This is a necessary and sufficient finite decision for each entire strip, with no additional unbounded input. The main conjecture still quantifies over all t.

**Capacity-restricted result.** For every j≥1 set C(j)=ceil(5(j+1)/2). On the interval 0≤m≤C(j) the actual ternary even-host pair (F_j(m),F_{j+1}(m)) has the ordered-ratio and strong coefficientwise two-capacity comparisons used in theorem.md. Nondecreasing entries and support are already known. For 1≤j≤10 these are fixed integer checks from the root recurrence in terminal.py, using dense.py 3 5 2. For j≥11 we have C(j)≤3(j−1). Hence for every m≤C(j) all balanced children have size ≤j−1: a qualifying j- or (j+1)-copy cannot be wholly inside one child. Both columns therefore exactly equal consecutive coefficients of the product of their lower-column pairs on every needed capacity, including a residue carry. With p=floor(j/3) all these child capacities are at most ceil(C(j)/3)≤C(p), since j+1≤3(p+1). Apply the ordered sibling coefficient argument and changing-child comparison of B2/strong.md inductively to the smaller pair. Equivalently extend that smaller pair constantly outside its certified interval, as in theorem.md, then apply the comparison to its pure crossing lift, which agrees with the two genuine columns on the required interval. All three residues of j and every base/support boundary are covered.

**Strip localization.** The proof of theorem.md works with any Q≥1 such that 2Q>t, and requires the finite box assumption only at a terminal pair j=q,q+1 for q=Q,...,3Q−1 and at k<3Q. In each case only capacities m with 0≤m−j≤t are used for testing all-host extremality. Thus the finite box may itself be intersected with the strip. Here 2Q>t for t≥1 (also for t=0). Every terminal testing interval up to q+1+t lies within C(q), because t≤3Q/2≤3(q+1)/2. The capacity-restricted result proves *all* terminal comparisons with a single fixed ten-column certificate independent of t. Applying the strip criterion now gives the theorem; the converse is immediate.
A test over n≤N inside the strip can be run on all unordered shapes, or by root partitions. For a subset-count root test on the bounded strip, every nonzero crossing product has only nonnegative deficits summing to the parent deficit; contained copies likewise have smaller nonnegative deficit. Induction on host size therefore reduces the finite interval test to partitions with even children. This is a finite computation for each t, not one computation for all t.

**Root-score corollary.** For any k=3p+b with p≥1 and k≥3, when t=n−k<2p and p+1+t≤C(p), every padded root split with even children has score ≤F_k(n). If it can cross, every capacity is ≤p+1+t and within-child coexistence would require t≥2p. The preceding pair comparisons then balance the vector. At a split without crossing, superadditivity settles it. The balanced n-host has no contained contribution in this regime (and a nonnegative contained contribution would only strengthen the bound). This is unconditional for root scores, and therefore constrains any first failure without assuming arbitrary smaller hosts are extremal. The all-host strip assertion above deals separately with inherited violations.

Derived by the coordinator from the prior hierarchical theorem and the owner's request for a target-size mechanism. No claim of external review or priority.

## E2/EFFECTIVE.md 00257a61342d1d7545a2e824b39afd0a122f8579431f4666e97c99fc479a7c77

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
