# M2 independent verdict, first candidate

The source-only reconstruction was sent and frozen before packet two. I reviewed the frozen candidate in candidate.md. This packet proves partial results. It contains neither a general proof nor a source-level counterexample to Conjecture 1.1.

| Candidate | Disposition and quantifiers |
| --- | --- |
| Marked-cell incidence and one-extension | Accepted. The incidence inequality holds for every host at all sizes; sharpness for E_n in the three stated bands transfers all-host base extremality at *the same n* to arbitrary intermediate target residues. See incidence.md. |
| Mixed local inheritance | Accepted with its four smaller-width extremality premises and lower pair inequalities, at the stated d,p and the patched ternary ranges. A local determinant comparison by itself does not bound every unequal root partition. See mixed.md. |
| First failing ternary width | Accepted. Conditional induction at width j yields P(3^h j) on the stated chain of earlier P(v),P(v+1) assumptions. In particular, a least failing width must be 1 or 2 modulo 3; no unconditional assertion for all multiples of 3 follows. See mixed.md. |
| Star seeds | Accepted. All-host maximality for E_(p d^h) for every d≥2, 1≤p≤d, h≥0, n≥p d^h. Combined with the marked-cell result it gives the stated unconditional bands. See seeds-cutoffs.md. |
| Shifted scalar curvature and finite cutoffs | Accepted with the stipulated smaller-width hypotheses. W_j(t)≤a_j L_j(t+j)^(j−2). The rational test bounds the remaining root-partition region in the conditional induction over width. Numerical cutoffs alone do not verify that finite region. See seeds-cutoffs.md. |
| Growing arity | Accepted. For p≥2, S=128(p+1)^3 and d≥max(12,2(p+1),ceil(2(S+p)/(p−1))), all k=dp+b (0≤b<d) satisfy all-host extremality at every n. See seeds-cutoffs.md. |
| Ternary scalar seeds | Accepted. The tail criterion and finite data certify all-host optimality for every m·3^h with 1≤m≤12. See seeds-cutoffs.md. |
| All-arity deletion strips | Accepted. A failure anywhere with n−k≤t, t≥1, implies one in d≤t+1,n≤5t in that strip; the converse is immediate. This is a per-t decision, not a computation for all t. See strip-switch.md. |
| Adjacent-width TP2 | Accepted after correction. The frozen proof's stronger 1/[ρ(d−v)] probability increment is invalid; equal weights at v=d−1 disprove it. The repaired denominator gives the required 1/(dρ). The conditional ratio theorem, including its quantitative large-host reserve, holds. See strip-switch.md and S2/tp-all-correction.md. |
| Ternary cyclic switch | Accepted for exactly three occupied cells unconditionally, and for all nine under the specified monotone high/low ratio (h=0 or 1 is direct). These concern a single transformation and selected occupancy subclasses. See strip-switch.md. |

Prior approved dependencies include the source-leaf-count recurrence, star extremality, balanced increment superadditivity, finite ternary columns through twelve, powers and twice powers for arbitrary arity, effective finite-width/finite-strip bridges, and the binary result. The previous exact reviews in R2/T2/Z2 were supplied after the source freeze. The new verification uses no assertions of truth from finite samples for an infinite region.

## Independently reconstructed finite evidence

Each checker below was run under execute.py with a live run directory, ≤30 seconds and ≤2,000,000 interpreter instructions per input. Every verified job exited zero. The three initial compatibility pilots, preserved in pilot-v1, failed before obtaining any mathematical output because the bounded language disallows generator expressions. count-v2 replaces that syntax; all three corrected pilots passed. Other archived unsuccessful computational attempts mentioned in the submission have no mathematical verdict. In particular, the older 54/81 numerical radius attempts are not reported as certified numerical cutoffs.

| Region | Independent result |
| --- | --- |
| Small mixed bases and patched ternary quotients | 326 jobs, 28,443 rows, 3 lower determinant and 4 upper curvature inequalities per row |
| Mixed analytic margins | All 19 nonexceptional (j,b) radii pass; j=1,b=0 is exact analytically |
| Scalar ternary seed checks | 799 jobs, 111,354 rows; all three scalar inequalities. Six analytic tail radii pass |
| Shifted curvature small d | All 10 direct and 7 coarse-start rational comparisons pass |
| Numeric finite cutoffs | All 19 archival numerical results that returned cutoffs pass independent checks of the per-orientation inequalities and their two finite caps |
| All-arity strip seed | 12 bivariate coefficient arrays checked by alternating binomial inversion |
| Conditional TP reserve | 492 jobs, 35,972 required cells; all weak/strong comparison tests pass |
| Ternary switch | 216 jobs covering 190 layouts. Three cells: 3,719 coefficient tests, 2,371 strict. Four marked positions in nine occupied cells: 13,728 tests over both monotone directions, 9,828 strict |
| Direct leaf-subset controls | Full induced shapes enumerated independently of the count recurrence: equality at d=3,i=h=1,n=6 and strictness at n=7; zero strong reserve at d=3,j=2,n=3 |

Per invocation the evidence has its input (.in), stdout (.out), diagnostics (.err), and process return value (.status), plus each batch's job manifest and summary. The archived evidence is `evidence-v1.tar.gz`; `evidence-members-v1.sha256` verifies individual files after extraction. Reproduce individual successful computations in a live run from the repository root, with the relevant file paths substituted:

    python3 execute.py runs/dary/reviews/M2/count-v2.py --run-dir runs/dary --seconds 30 --steps 2000000 < runs/dary/reviews/M2/mixed-v2/0.in

Use count-v2.py also for scalar-v2, tp-v2, and pilot-v2. Use the like-named constants-v1.py, cutoff-v1.py, control-v1.py, strip-v1.py, switch-v1.py for their corresponding *-results-v1 folders. The original failing pilots use count-v1.py. Compare to the saved stdout and status (stderr for diagnostics). Offline reproduction after a run closes omits --run-dir. The administrative drivers are included; their hard live cutoff was for this research window only.

**Status fields.** Correctness as individually stated above. Novelty not established. Personal human review not established. External peer review not established. These are independent AI mathematical verdicts and bounded exact integer checks.
