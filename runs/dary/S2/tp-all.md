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
