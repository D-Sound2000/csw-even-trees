Dependent exact artifacts in I2 are fixed at Git 603fb51b530e1c6369dec8cb3e166e85f7a44688.

## I2/third-block.md

# Every even target through three leaves per root branch

**Theorem.** For every d≥4, every 2d<k≤3d, and every n≥k, the even d-ary host on n leaves maximizes the count of induced copies of the even k-leaf d-ary tree among all n-leaf rooted trees of internal arities 2 through d. Together with the ternary k=7,8,9 results and the earlier star and one-or-two-leaf theorems this gives the conjectured finite maximum for every d≥3 and k≤3d.

**Credit and status.** Branch I2 derived the uniform estimates and certificate on 30 November 2026, extending the two-moving-branch technique developed for d=3 by branch C2 and the universal growth and concentration results developed by the coordinator. Dhruv Soundarapandian directed the investigation. The original conjecture and branch decomposition are due to Dossou-Olory and Wagner. The prior packet has a separate R2 review. The extension here awaits independent verification.

## 1. Branch counts and the far case

Write b=k−2d, so 1≤b≤d. The even target has d−b cherries and b three-leaf stars at its root, including all b=d when k=3d. Put A(t)=binomial(t,2), B(t)=c(E_3,E_t), L(t)=A(t)+z B(t) and F_k(t)=c(E_k,E_t). Both A and B are nondecreasing. Here and below z is a formal indeterminate, and polynomial inequalities compare each coefficient. On branch sizes v=(v_1,...,v_d), the crossing count for even children is [z^b]∏_i L(v_i). For arbitrary children the same coefficient gives an upper bound by the proved three-star theorem, since every leaf pair induces a cherry. Add Σ F_k(v_i) for the whole even-child score. Induction on host size transfers a bound for all root vectors to all hosts. Zero sizes pad a root of lower arity. If the smallest size s<2 the crossing count vanishes, and general superadditivity of F_k suffices.

For s≥2 let x be a largest part, y the sum of the others, and suppose x≥2(s+2). Each formerly positive crossing assignment has width h∈{2,3} at s and i∈{2,3} at x. Adding one leaf by cloning and averaging over its choice gives F_h(s+1)≥(1+h/s)F_h(s). Deletion and averaging gives F_i(x−1)≥(1−i/x)F_i(x). These use only the already proved smaller star and cherry optima. Thus the crossing gain under moving one leaf from x to s is at least [h−i(s+h)/x]/s times the old crossing score, using a uniform bound per positive assignment and the nonnegativity of new assignments. The numerator is ≥2−3(s+2)/x≥1/2: it increases with h because x≥i. As y≥(d−1)s≥2s, the gain is ≥P/y, with P the old crossing count. If the transfer loses overall, then P≤y U_k(x), where U_k=ΔF_k is nonnegative and nondecreasing. The coordinator's unconditional growth inequality F_k(x+y)≥F_k(x)+F_k(y)+yU_k(x) and superadditivity of F_k place the old score below F_k(n). A nonlosing transfer decreases the integer sum of squared part sizes until balance or a score already bounded is reached. It therefore suffices to prove every comparable transfer is nonlosing, i.e. s≥2 and s+2≤x≤2s+3.

## 2. Uniform estimates for the three-star

Set α=(d−2)/(2(d+1)), β=(d−2)/d. With u=ΔB and w=Δ²B, for t≥0 one has

    αt(t−1) ≤ u(t) ≤ αt(t+2),       0≤w(t)≤β(t+2),
    αt(t−1)(t−2)/3 ≤ B(t) ≤ α(t³−t)/3.

For t=dq+r the one changed balanced child gives

    u(t)=u(q)+binomial(d−1,2)q²+(d−2)rq+binomial(r,2).

Inserting the lower bound for u(q) exceeds the desired lower bound by α(d−1+2r)q+(1/2−α)r(r−1)≥0. Inserting the upper bound leaves slack 2α(d−1−r)q+3r(d−1−r)/(2(d+1))≥0. Both start at u(0)=0. For r<d−1 the mixed derivative on two distinct children gives w(t)=(d−2)q+r=βt+2r/d≤β(t+2). At a carry w(t)=w(q), giving the bound by induction. The lower bound on B follows by summation. For the upper bound, let v_i be the branch sizes. On each triple of distinct positions the six monomials v_i² v_j have sum at least six times the triple product. Summing gives (d−2)Σ_{i≠j}v_i²v_j≥6e_3(v). Thus (Σv_i)^3−Σv_i³≥[6+18/(d−2)]e_3(v)=(3/α)e_3(v). Induction with the exact crossing count e_3(v) proves the upper bound. The estimates give α>0 and β/α=2(d+1)/d≤5/2 for d≥4.

## 3. A second-difference envelope for each target

Let W_k=Δ²F_k. For t≥0 and H=ceil(t/d)+1 we claim

    W_k(t) ≤ [z^b] H²(1+α H z)² (H²/2+α H³ z/3)^(d−2).             (1)

At t=dq+r with r<d−1 the two consecutive increments go to distinct smallest children. The within terms cancel; the crossing mixed difference is the coefficient of (q+u(q)z)² times d−2 factors L at q or q+1, each argument at most ceil(t/d). Since u(q)≤α(q+1)² and B(v)≤αv³/3 this yields (1).

At r=d−1, both increments may act at the same child. Set a=q+1, H=a+1. The exact difference is W_k(q) plus [z^b](1+w(q)z)L(a)^(d−1). Factor off d−2 copies of the upper branch factor H²/2+αH³z/3. For the remaining pair of factors use the coefficientwise inequality, with v=αHz,

    (1+(β/α)v)(1/2+v/3) ≤ (8/9)(1+v)² .

Its coefficients are at most 1/2, 19/12 and 5/6, respectively, as β/α≤5/2. This pays the carry root summand using at most 8/9 of (1). For a≥2, ceil(q/d)+1≤2(a+1)/3 since q=a−1, d≥3 and ceil((a−1)/3)≤(a+1)/3. Each coefficient of the right side of (1) is homogeneous in H with exponent 2d−2+b≥7. Since (2/3)^7<1/9, the inherited W_k(q) fits in the remaining 1/9 by induction. At a=1, q=0 and W_k(0)=0. This proves the claim at every size.

## 4. The gain for comparable moves with s≥30

Write δ=x−s−1≥1. The change from L(x)L(s) to L(x−1)L(s+1), divided by δ, has constant coefficient s(x−1)/2, linear coefficient G/δ and quadratic coefficient J/δ. With bars denoting averages over t=s,...,x−2 and μ=(x+s−2)/2, telescoping gives

    G/δ = μu(s)−A(s) average(w(t)) + s average(u(t))−B(s),
    J/δ = u(s) average(u(t))−B(s) average(w(t)).

These statements follow also by subtracting the direct pair products, with G the change in the mixed term and J the change in the three-star product. Since average(t(t−1))≥μ(μ−1), the preceding estimates give

    J/δ ≥ α² s(s−1)[μ(μ−1)−(5/6)(s+1)(μ+2)],
    G/δ ≥ αs[μ(μ−1)−(s−1)μ/4−(5/2)(s−1)−(s²−1)/3].

Both brackets are increasing for μ≥s≥2. In the first case the value at μ=s is (s²−21s−10)/6; in the second it is 5s²/12−13s/4+17/6. For s≥30 this gives J/δ≥α² s⁴/24 and G/δ≥α s³/4: for J use (29/30)(1−21/30−10/30²)/6>1/24. Hence the full pair-polynomial gain divided by δ is at least

    s²/2 + (αs³/4)z + (α² s⁴/24)z².                                 (2)

Also L(s)≥(9/20)s²+(3/10)α s³ z, by section 2 at s≥30. For t in the transfer interval, section 3 has H=ceil(t/d)+1≤2s/d+2≤s/2+2≤3s/5. This implies

    H²/2+α H³ z/3 ≤ (2/5)L(s).

Since d≥4, raising to power d−2 costs a factor at most 4/25. Now

    (4/25) H²(1+αH z)² ≤ s²/2 + (α s³/4)z + (α² s⁴/24)z².

Indeed the three scalar ratios are bounded using H/s≤3/5, giving 36/625≤1/2, 216/3125≤1/4, and 324/15625≤1/24. Every other branch has size at least s, so multiplying (2) by their L factors dominates the right side of (1) coefficientwise, for every t in the interval. The within loss is Σ_{t=s}^{x−2}W_k(t), a sum of exactly δ terms. Thus the crossing gain pays the entire within loss, uniformly for d≥4 and b=1,...,d.

## 5. The finite remainder and unbounded arities

For 2≤s≤29 the comparable range has x≤61. If x≤d, every branch size used at the two moving positions is in the star range: B(t)=binomial(t,3). All within counts at those positions vanish since x<k. The constant coefficient of the pair gain is nonnegative. Its quadratic coefficient equals δ A(x−1)A(s)/3 and its linear coefficient equals s binomial(x−1,3)−(x−1)binomial(s,3)≥0, since binomial(t,3)/t is nondecreasing for t≥1. This covers every d≥61, as well as the omitted pairs for smaller d.

It remains to check 4≤d≤60 and d<x≤2s+3. The independent finite program for this derivation constructs the balanced triple-star and F_k rows through n=61 directly by elementary-symmetric/dense polynomial products. For each admissible extreme pair it subtracts the three coefficients of L(x)L(s) from those after the transfer and verifies their nonnegativity. Since L is coefficientwise nondecreasing, the worst contribution from the other d−2 branch positions is attained when they all have size s. Only b with 2d+b≤x can have a positive within loss. For those b it checks directly

    [z^b](L(x−1)L(s+1)−L(x)L(s)) L(s)^(d−2)
       + F_k(s+1)−F_k(s) + F_k(x−1)−F_k(x) ≥ 0.

The loops enumerate 13,398 extreme pairs and 43,584 coefficients with possible within loss. Every comparison passed. The least gain among the latter coefficients was 1,556. Cases with zero loss only required coefficient nonnegativity and can tie. The exact integer checker is third-block-check-v1.py, with each arity's versioned input, stdout, stderr and exit status in third-block-outputs/. All 57 calls exited 0. Replay each arity from the repository root, replacing D by its integer value:

    python3 execute.py runs/dary/I2/third-block-check-v1.py --run-dir runs/dary --seconds 30 --steps 2000000 < runs/dary/I2/third-block-outputs/input-D-v1.json

This covers all comparable transfers. Section 1 then gives the root comparison at every size and the claimed all-host theorem.

## I2/third-block-check-v1.py

def multiply(coeffs, a, b):
    out = [0]*(len(coeffs)+1)
    for j in range(len(coeffs)):
        out[j] = out[j]+a*coeffs[j]
        out[j+1] = b*coeffs[j]
    return out


def solve(data):
    if type(data) is not dict or len(data)!=1 or "d" not in data:
        return {"error":"input"}
    d = data["d"]
    if type(d) is not int or d<4 or d>60:
        return {"error":"arity"}
    A = [0,0]
    B = [0,0]
    table = [[0]*(d+1),[0]*(d+1)]
    for n in range(2,62):
        q,r = n//d,n%d
        branches = [q]*(d-r)+[q+1]*r
        # e3 of the balanced branch sizes, via a truncated product.
        e1,e2,e3 = 0,0,0
        for t in branches:
            e3 = e3+t*e2
            e2 = e2+t*e1
            e1 = e1+t
        A.append(n*(n-1)//2)
        B.append((d-r)*B[q]+r*B[q+1]+e3)
        row = [0]*(d+1)
        if n>=2*d+1:
            p = [1]
            for t in branches:
                p = multiply(p,A[t],B[t])
            for j in range(1,min(d,n-2*d)+1):
                row[j] = p[j]+(d-r)*table[q][j]+r*table[q+1][j]
        table.append(row)
    checked_pairs = 0
    checked_scores = 0
    smallest_positive_size = None
    for s in range(2,30):
        if 2*s+3>=2*d+1:
            midprod = [1]
            for i in range(d-2):
                midprod = multiply(midprod,A[s],B[s])
            # zero pad so any of b,b-1,b-2, for 1<=b<=d, is safe to index.
            midprod = [0,0]+midprod+[0,0]
        for x in range(s+2,2*s+4):
            if x>d:
                low = A[s+1]*A[x-1]-A[s]*A[x]
                mid = A[s+1]*B[x-1]+B[s+1]*A[x-1]-A[s]*B[x]-B[s]*A[x]
                high = B[s+1]*B[x-1]-B[s]*B[x]
                if min(low,mid,high)<0:
                    return {"failed_kernel":[d,s,x,low,mid,high]}
                checked_pairs += 1
                for b in range(1,min(d,x-2*d)+1):
                    crossing = midprod[b+2]*low+midprod[b+1]*mid+midprod[b]*high
                    gain = crossing+table[s+1][b]-table[s][b]+table[x-1][b]-table[x][b]
                    if gain<0:
                        return {"failed_transfer":[d,s,x,b,gain]}
                    if smallest_positive_size is None or gain<smallest_positive_size:
                        smallest_positive_size = gain
                    checked_scores += 1
    return {"d":d,"kernel_pairs":checked_pairs,"with_possible_loss":checked_scores,"least_tested_gain":smallest_positive_size}

## I2/third-block-outputs/summary-v1.json

[
  {
    "d": 4,
    "kernel_pairs": 489,
    "with_possible_loss": 1873,
    "least_tested_gain": 1556
  },
  {
    "d": 5,
    "kernel_pairs": 487,
    "with_possible_loss": 2267,
    "least_tested_gain": 138239
  },
  {
    "d": 6,
    "kernel_pairs": 484,
    "with_possible_loss": 2612,
    "least_tested_gain": 17699999
  },
  {
    "d": 7,
    "kernel_pairs": 480,
    "with_possible_loss": 2899,
    "least_tested_gain": 3105843749
  },
  {
    "d": 8,
    "kernel_pairs": 476,
    "with_possible_loss": 3118,
    "least_tested_gain": 716232876470
  },
  {
    "d": 9,
    "kernel_pairs": 471,
    "with_possible_loss": 3260,
    "least_tested_gain": 210057911074815
  },
  {
    "d": 10,
    "kernel_pairs": 466,
    "with_possible_loss": 3315,
    "least_tested_gain": 76339234095759359
  },
  {
    "d": 11,
    "kernel_pairs": 460,
    "with_possible_loss": 3275,
    "least_tested_gain": 33664721788300781249
  },
  {
    "d": 12,
    "kernel_pairs": 454,
    "with_possible_loss": 3147,
    "least_tested_gain": 17706598307938525390624
  },
  {
    "d": 13,
    "kernel_pairs": 447,
    "with_possible_loss": 2949,
    "least_tested_gain": 10948898526404542044143615
  },
  {
    "d": 14,
    "kernel_pairs": 440,
    "with_possible_loss": 2698,
    "least_tested_gain": 7862730489058335940237713407
  },
  {
    "d": 15,
    "kernel_pairs": 432,
    "with_possible_loss": 2412,
    "least_tested_gain": 6489119412391108728768445597229
  },
  {
    "d": 16,
    "kernel_pairs": 424,
    "with_possible_loss": 2108,
    "least_tested_gain": 6098882302333147745067352294921874
  },
  {
    "d": 17,
    "kernel_pairs": 415,
    "with_possible_loss": 1800,
    "least_tested_gain": 6475879308230142197759999999999999999
  },
  {
    "d": 18,
    "kernel_pairs": 406,
    "with_possible_loss": 1497,
    "least_tested_gain": 7713769775284346584404158164856089870335
  },
  {
    "d": 19,
    "kernel_pairs": 396,
    "with_possible_loss": 1209,
    "least_tested_gain": 10242977412874376252030612207422240379056553
  },
  {
    "d": 20,
    "kernel_pairs": 386,
    "with_possible_loss": 945,
    "least_tested_gain": 15077645220965048289172108456779898641465355724
  },
  {
    "d": 21,
    "kernel_pairs": 375,
    "with_possible_loss": 715,
    "least_tested_gain": 24478590715553927975513167371199999999999999999999
  },
  {
    "d": 22,
    "kernel_pairs": 364,
    "with_possible_loss": 525,
    "least_tested_gain": 43630492324300388808833776801220999999999999999999999
  },
  {
    "d": 23,
    "kernel_pairs": 352,
    "with_possible_loss": 372,
    "least_tested_gain": 85021582762939606402178037847759848468538444785799398005
  },
  {
    "d": 24,
    "kernel_pairs": 340,
    "with_possible_loss": 252,
    "least_tested_gain": 180444771517275087744027200966559866011780492041778682186126
  },
  {
    "d": 25,
    "kernel_pairs": 327,
    "with_possible_loss": 161,
    "least_tested_gain": 415635749870287260586544589139351977768022878509875524764958719
  },
  {
    "d": 26,
    "kernel_pairs": 314,
    "with_possible_loss": 95,
    "least_tested_gain": 1035697353229475099999999999999999999999999999999999999999999999999
  },
  {
    "d": 27,
    "kernel_pairs": 300,
    "with_possible_loss": 50,
    "least_tested_gain": 2783612652426567891103401991290664518885478173615410923957824707031249
  },
  {
    "d": 28,
    "kernel_pairs": 286,
    "with_possible_loss": 22,
    "least_tested_gain": 8047115068528376360802421541085233603834997054590851610807171460551903000
  },
  {
    "d": 29,
    "kernel_pairs": 271,
    "with_possible_loss": 7,
    "least_tested_gain": 24958095446193845525329235590346499946991242622267339680375487268151231512575
  },
  {
    "d": 30,
    "kernel_pairs": 256,
    "with_possible_loss": 1,
    "least_tested_gain": 82848179175086174099218251254959069961722224618393395496109211956683699220643839
  },
  {
    "d": 31,
    "kernel_pairs": 240,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 32,
    "kernel_pairs": 225,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 33,
    "kernel_pairs": 210,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 34,
    "kernel_pairs": 196,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 35,
    "kernel_pairs": 182,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 36,
    "kernel_pairs": 169,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 37,
    "kernel_pairs": 156,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 38,
    "kernel_pairs": 144,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 39,
    "kernel_pairs": 132,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 40,
    "kernel_pairs": 121,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 41,
    "kernel_pairs": 110,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 42,
    "kernel_pairs": 100,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 43,
    "kernel_pairs": 90,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 44,
    "kernel_pairs": 81,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 45,
    "kernel_pairs": 72,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 46,
    "kernel_pairs": 64,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 47,
    "kernel_pairs": 56,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 48,
    "kernel_pairs": 49,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 49,
    "kernel_pairs": 42,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 50,
    "kernel_pairs": 36,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 51,
    "kernel_pairs": 30,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 52,
    "kernel_pairs": 25,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 53,
    "kernel_pairs": 20,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 54,
    "kernel_pairs": 16,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 55,
    "kernel_pairs": 12,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 56,
    "kernel_pairs": 9,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 57,
    "kernel_pairs": 6,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 58,
    "kernel_pairs": 4,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 59,
    "kernel_pairs": 2,
    "with_possible_loss": 0,
    "least_tested_gain": null
  },
  {
    "d": 60,
    "kernel_pairs": 1,
    "with_possible_loss": 0,
    "least_tested_gain": null
  }
]

## coordinator/growth.md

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

## C/star3-proof.md

# The three-leaf target in every arity

**Statement.** For every integer d ≥ 2 and n ≥ 3, the even d-ary host on n leaves maximizes the number of copies of the even three-leaf target among all n-leaf d-ary hosts. When d = 2 every triple has the unique three-leaf binary shape. For d ≥ 3 the target is the three-leaf star.

**Provenance.** Independent research branch C, 2026-11-30. The statement under investigation and the root-counting recurrence are from Dossou-Olory and Wagner, Conjecture 1.1 and Lemma 2.1. The incremental estimates, transfer-versus-dominance argument, and partial theorem below were derived by branch C, with no claim of literature priority.

### Root formulation and three estimates

Fix d ≥ 3. Write f(n) for the number of three-stars in the even n-leaf tree and set f(0) = 0. For a vector of d nonnegative integers with at least two nonzero entries, the score
$$
 F(a_1,\ldots,a_d)=\sum_i f(a_i)+e_3(a_1,\ldots,a_d)
$$
counts three-stars in the tree obtained by placing even branches of those leaf sizes below a common root. Here e_j is the elementary symmetric polynomial, and zero entries are empty branches. The formula follows by partitioning triples according to whether their leaves occupy one root branch or three. For a balanced integer vector of total n the score equals f(n). A vector with only one positive entry also has score f(n).

Set u(n) = f(n+1) − f(n), w(n) = u(n+1) − u(n), and b = (d−2)/(2(d+1)). Writing n = dq+r with 0 ≤ r < d, adding one leaf to a smallest branch gives
$$
 u(n) = u(q) + \binom{d-1}{2}q^2+(d-2)qr+\binom r2.
$$
Indeed, the extra root-spanning three-stars are counted by e_2 of the d−1 unchanged branch sizes, of which r have size q+1. This holds for n=0,1 as a direct check with f(0)=f(1)=f(2)=0. The recurrence gives
$$
 w(dq+r)=
 \begin{cases}(d-2)q+r,&r<d-1,\\w(q),&r=d-1.\end{cases}
$$
In particular for all n ≥ 0
$$
 0\le w(n)\le (d-2)(n+2)/d,\qquad u(n)\ge b n(n-1). \tag{1}
$$
The first bound follows from r ≤ d−2 in the first case and induction in the carry case. To check the second including its constants, put h(n)=u(n)−bn(n−1). Substitution gives
$$
 h(dq+r)=h(q)+b(d-1)q+2bqr+(\tfrac12-b)r(r-1).
$$
Every extra term is nonnegative, and h(0)=0.

We also need
$$
 f(y)\le b(y^3-y)/3. \tag{2}
$$
For any d nonnegative real branch sizes of sum m one has
$$
 (b/3)(m^3-\sum_i a_i^3)\ge e_3(a).
$$
After multiplying by 2(d+1), this is equivalent to
$$
 (d-2)\sum_{i\ne j}a_i^2a_j\ge6 e_3(a).
$$
For each unordered triple of indices the sum of its six ordered monomials of the form a_i²a_j is at least six times its product by AM–GM. Sum this over all triples. Induction on the even tree now gives (2), with a leaf contributing zero.

### Balancing or a dominant branch

We prove F(a) ≤ f(n) for every nonnegative integer vector of total n, by strong induction on n. Vectors containing just one positive part and balanced vectors are immediate. Otherwise let x be a largest part, s a smallest part, z the sum of the remaining d−2 parts, and y=n−x=z+s. Then x ≥ s+2 and y ≥ 1. A unit transfer from x to s gains (x−s−1)z in e_3 and loses u(x−1)−u(s) in the branch terms. By summing (1) for w from s through x−2, the loss is at most
$$
 (x-s-1)\,(d-2)(x+s+2)/(2d).
$$
If z is at least this last factor after division by x−s−1, the transfer does not decrease F. It strictly decreases the sum of the squares of the parts. Continue transfers as long as that condition holds. The process reaches a balanced vector or a vector satisfying
$$
 z<(d-2)(x+s+2)/(2d).
$$
In the latter case s ≤ y/(d−1), z ≥ (d−2)y/(d−1), and therefore
$$
 (2d-1)y < (d-1)(x+2),\qquad x>2y-2+y/(d-1). \tag{3}
$$

Write t for the other d−1 parts. Induction at their total y gives
$$
 F(a)= f(x)+\sum_i f(t_i)+e_3(t)+xe_2(t)
 \le f(x)+f(y)+x\frac{(d-2)y^2}{2(d-1)}. \tag{4}
$$
To apply induction, pad t with one zero. The estimate of e_2(t) follows from Cauchy–Schwarz for d−1 coordinates. On the other hand, summing (1) from x through x+y−1 and subtracting (2) gives
$$
 f(x+y)-f(x)-f(y)\ge b\{xy(x+y-2)-y(y-1)\}. \tag{5}
$$
Thus (4) proves the desired bound whenever
$$
 x\ge 2+2y/(d-1)+(y-1)/x. \tag{6}
$$
If y ≥ 4, (3) implies x ≥ 2y−1 ≥ y+3, which implies (6). For y=3, (3) implies x ≥ 6 when d=3 and x ≥ 5 when d ≥ 4. Both imply (6). For y=2, f(y)=0 and e_2(t) ≤ 1 because the parts are integers. Estimate (1) gives f(x+2)−f(x) ≥ 2b x² ≥ x when x≥4, since b≥1/8. The only smaller possible x under (3) is x=3; this forces d≥4, whence b≥1/5 and again 2b x²≥ x. Finally y=1 gives e_2(t)=f(y)=0, and f is nondecreasing by (1). This settles the dominant case and finishes the induction on vectors.

For an arbitrary admissible tree, apply the score inequality at its root and ordinary induction to its branches. Their counts are at most f(a_i), so the tree has at most f(n) copies. Empty branches allow every internal arity from two through d. The even tree attains f(n) by definition.

### Scope

This argument is only for k=3. Its crossing term e_3 depends only on the branch sizes, which makes the additive recurrence possible. For k>d the root-spanning term generally depends on counts of multiple smaller shapes.

## C/star-proof.md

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

## C/one-or-two-proof.md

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
