# Finite, unrestricted-host extremality at ternary widths 13, 14, 15

Use the conditional finite decision of E2/EFFECTIVE.md and the independently audited shift of cutoffs/shift.md. The child widths of 13,14 are 4,5; for 15 only 5 is used. These are established against every host. The exact rational closure at s≥2560 for 13,14, and s≥3072 for 15 is in cutoffs/d3k{13,14,15}.{json,out,err,exit}; the cutoff programs include the possible unused adjacent column. The far absorption lemma in coordinator/growth.md and superadditivity cover zeros, smaller branches and the far alternative. For remaining triples s≤m≤x we certify the score change (s+1,m,x−1) minus (s,m,x) is nonnegative whenever x≥s+2 and s≥p=floor(k/3).

In the interval A≤x≤B write f(u)=F_p(u), g(u)=F_(p+1)(u) and U_h(u)=h(u+1)−h(u). The change of the two moving factors for type f,f is bounded below by U_f(s) f(A−1)−f(s) U_f(B−1), since f and U_f increase weakly on all arguments. For the mixed type sum the analogous two bounds in opposite orientations; the pure g type uses g,g. Denote the three resulting lower bounds L0,L1,L2. Their indices count larger selected branch types on the moving pair. The within-child cost is bounded below with its sign by U_k(s)−U_k(B−1). At residue b this cost plus f(m)L_b+g(m)L_(b−1) lower bounds the total change (out-of-range L entries zero). The certificate first checks nonnegativity of every needed L_i, allowing replacement m=s. If the interval bound fails, bisect until certified or a singleton fails. The computation checks exactly s+2≤x<i_max(s+p)/(p−1/2). Proved intervals include every such integer independently of the bisection heuristics.

Adaptive check results:
|k|s range incl.|guarded successful jobs|extreme pairs|certified intervals|
|---|---|---:|---:|---:|
|13|4..2559|512|1,414,381|71,117|
|14|4..2559|477 + 86|1,414,381|71,133|
|15|5..3071|614|536,385|65,747|

The first step-five k=14 job beginning at 2389 exceeded the instruction budget, so does not supply a mathematical verdict. The step-two jobs from 2389 to 2559 replace it and continue to the endpoint. Outputs and original diagnostics are preserved, including a pilot using an unsupported list method. The finite sums of squares strictly decrease with each accepted transfer; a far partition absorbed directly requires no move. Strong induction on host size supplies contained counts from smaller genuine hosts. Thus every host of degree at most three has at most F_k(n) copies, for all n≥k at these three widths. The proof mechanism and the executable checks were developed by the coordinating AI. A separate review is recorded under reviews/Q2.
