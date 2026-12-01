# The finite extremality theorem

For all integers d ≥ 2 and positive k ≤ n, every n-leaf rooted tree T with internal outdegree between two and d satisfies

    c(E_k^d,T) ≤ c(E_k^d,E_n^d).

Each unordered set of k leaves counts once. Restrict to the paths joining the selected leaves and suppress unary vertices. The even host realizes a maximum; other shapes can tie. When k>n both counts are zero and the density quotient has a zero denominator. The statement concerns finite hosts, including hosts with internal degrees smaller than d. [Dossou-Olory and Wagner, Conjecture 1.1](https://ajc.maths.uq.edu.au/pdf/81/ajc_v81_p001.pdf)

## What the root comparison measures

The one-leaf even tree is a leaf. From 2 to d leaves the even tree is a star. Beyond d leaves its root has d even branches whose sizes differ by at most one. Write k=dp+b with 0≤b<d, and pad the host root with empty branches up to d slots. For k≥2 a selected set that lies wholly in branch i contributes that branch's copy count. Every other copy determines the b places for the larger child width. Its contribution is the coefficient of z^b in the product of the d slot polynomials c(E_p,T_i)+z c(E_{p+1},T_i). The empty pattern on a slot contributes one. This counts each repeated target branch configuration exactly once. The k=1 count is the host's leaf count.

For any admissible host, smaller target and smaller host inductions allow replacing its branches by even trees of their respective sizes. It is sufficient to bound the resulting root-partition score by the score at the balanced partition. The reverse implication follows by realizing an arbitrary partition by such a host. A root partition may have missing branches. The frozen proof explicitly covers that possibility, including when the crossing term vanishes.

| d | k | Even child sizes of the host root | Within children | Crossing the root | Total |
|---:|---:|---|---:|---:|---:|
| 3 | 4 | 4, 4 | 2 | 0 | 2 |
| 3 | 4 | 2, 2, 4 | 1 | 40 | 41 |
| 3 | 4 | 2, 3, 3 | 0 | 45 | 45 |
| 3 | 3 | 1, 1, 8 | 20 | 8 | 28 |
| 3 | 3 | 1, 2, 7 | 13 | 14 | 27 |
| 3 | 3 | 3, 3, 4 | 4 | 36 | 40 |

The second and third rows illustrate how five new crossing copies pay for one lost within-child copy. The last three rows show why unconditionally moving one leaf toward balance would give an invalid proof. One such move takes 28 copies to 27; the globally balanced host has 40. Each entry was verified by literal leaf-subset enumeration, canonical unordered tree shapes and suppression in `literal-examples.cjs`.

## Where unbounded parameters enter the proof

The binary theorem is an established input. The preceding ternary proof was replayed and audited. At d≥4 the mixed determinant at a carry is restored by a weighted comparison of the two smaller target widths. The root estimates for d≥12 are analytic. For arities 4 through 11, the unscaled terminal range is finite, while a separate depth-independent error bound reduces arbitrary larger widths to finitely many normalized target digits and endpoint cells. These two regimes give 2,097,278 and 1,570,051 cases. The argument reducing arbitrary depth to those cells is essential for the all-k conclusion.

The complete original proof, antecedents, exact scripts and source-first verdicts are in the main archive. The later direct LOW test makes the unscaled segment particularly easy to audit on its own. It gives coefficientwise lower bounds at the two moving branches, which can then be multiplied by the minimum allowed size of every unaffected branch. The original normalized proof is still needed at arbitrary depth.

At k=2 every pair of distinct leaves induces the two-leaf star, so every host is a maximizer. This gives an immediate source-level example of a tie.
