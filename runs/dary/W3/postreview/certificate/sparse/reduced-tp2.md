# Replaying the inherited adjacent-width determinant

The inherited proof uses f=Fⱼ, g=Fⱼ₊₁ and D=f(n)g(n+1)−g(n)f(n+1). Its finite checker requires D≥0 at n<dj−1, and 2ʲnD≥f(n)g(n) from n=dj−1 onward. The original scripts are `runs/dary/S2/tp-all.py` and `runs/dary/S2/tp-all/`, with the proof and correction in `S2/tp-all.md` and `S2/tp-all-correction.md`. A reviewer reconstructed the original domain from those sources. The eligible widths satisfy 3≤d≤17 and 2≤j≤min(7,d−1), or 3≤d≤10 and d≤j≤20. In either part max(j+1,d(j−1))≤n<2j².

## Analytical cutoff

On the positive support of f,g, clone at width j+1 and deletion at j give g(n+1)/g(n)≥1+(j+1)/n and f(n+1)/f(n)≤1+j/(n+1−j). At a least failing width of the full theorem these estimates are invoked only at smaller widths for which the required extremality has been established. Subtraction yields nD/(fg)≥(n+1−j²)/(n+1−j). Hence the weak branch holds when n≥j²−1. For n≥j² the right hand side is at least 1/(j²−j+1)≥1/2ʲ. The power inequality follows from 2j≤2ʲ for j≥1 and induction on j. Both denominators are positive throughout the finite domain.

In the first family d>j, and d(j−1)≥j²−1. The only possible endpoint below j² is weak because dj−1>j²−1. In the second family d≤j, so at n=j²−1 the strong branch applies. After the cutoff the union is exactly 3≤d≤10, d≤j≤20, max(j+1,d(j−1))≤n<j². The cutoff pays 22,726 of the original 35,972 triples. Direct signed integer checks pass on all 13,246 remaining triples in 116 columns. Of these, 596 are weak and 12,650 strong. The only equality in the original weak branch occurs at (d,j,n)=(3,2,3).

The residual comparisons also admit 1,130 intervals. This representation uses scalar log concavity within intervals. A separate exact audit checked all 24,232 required scalar inequalities. For formal replay, the direct residual comparison has fewer individual inequalities and avoids this dependency. [Independent arithmetic, full interval arrays and code](https://chatgpt.com/space/page_3ad5fa62e3b88191b640d95563a74b25)

## Formalization assets

The generator below extends the saved sparse profile evaluator. Save `sparse-profile.cjs` and `fixtures.json` from the linked evaluator together with `tp2-sparse.cjs` below. `node tp2-sparse.cjs fixtures.json` replays the combined trace. A new output directory can be supplied as the third argument. The checker uses additive comparisons for natural numbers, so a negative signed determinant cannot be hidden by truncated subtraction. [Sparse evaluator and original fixtures](https://chatgpt.com/space/page_a30129c3874881918aa0238d799e1d4e)

The combined trace contains 28,095 distinct values over 19,194 requested inputs. It generates 29 Lean source modules, including point lemmas and a binary interval proof for every residual (d,j,n), and includes the previous 1,535 normalized endpoint propositions. A separate parser verified the point arguments, all 116 column ranges and their coverage across 8 arities. Removing a row, redirecting an adjacent profile value, or substituting a different column causes rejection. The generated Lean modules and the rational arithmetic draft have not been compiled. The all-arity theorem still requires its other source and induction lemmas.

Dhruv Soundarapandian enabled this proof campaign and directed the unrestricted strategy. The third full-target reviewer recovered the original certificate statement, the coordinator derived and independently checked the quantitative cutoff and wrote the combined source generator, and the root worker implemented the separate interval and all-cell replay. The source-tree worker produced the sparse recurrence generator used here. The frozen unrestricted global proof is unchanged.
