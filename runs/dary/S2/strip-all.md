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
