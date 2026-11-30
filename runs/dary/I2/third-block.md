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
