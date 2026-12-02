# A direct test for the entire finite low-width domain

The two untouched subtrees in the quaternary exceptions first suggested this test. The same argument works for every arity and every target residue whenever its two integer inequalities hold. It applies to all 2,097,278 pairs in the low-width part of the accepted unrestricted proof. Two independent computations have checked all 16,819,486 residue comparisons.

## What the finite comparison proves

Fix d, p, s, x with p≥1, s≥p and x≥s+2. Put Y(m)=Fₚ(m)+zFₚ₊₁(m), where F is the even-in-even leaf-subset count. Set D(z)=Y(s+1)Y(x−1)−Y(s)Y(x). Suppose all three coefficients of D are nonnegative. For k=dp+b, 0≤b<d, suppose the zᵇ coefficient of D(z)Y(s)^(d−2) is at least Fₖ(x)−Fₖ(x−1)−Fₖ(s+1)+Fₖ(s). Then moving one leaf of capacity from x to s in the even-child root comparison cannot decrease the score for that k. The other d−2 capacities can have any values at least s.

Indeed, let the untouched capacities be tᵢ. The difference in crossing copies is exactly the zᵇ coefficient of D(z)∏ᵢY(tᵢ). Repeated target widths contribute automatically in the polynomial coefficient. Counts Fₚ and Fₚ₊₁ are nondecreasing in host size, so the product dominates Y(s)^(d−2) coefficientwise. Multiplication by D preserves this order. Copies confined to a single child give the stated cost. The argument involves no division and also covers Fₚ₊₁(s)=0 when s=p. The case b=0 is the canonical representation of a divisible target width.

The source-level root reduction first bounds each child by its even counterpart, using smaller hosts for within copies and smaller target widths for crossing copies. The direct comparison then replaces both endpoints by even children of the new sizes. The sum of squares of child capacities decreases by 2(x−s−1), ensuring that a chain of transfers is finite. The original proof's other cases govern any later partition outside this finite domain, including roots with missing branches.

## Exact certificate

The bounds are 4≤d≤11, 3≤p<d ceil(24/d), p≤s<24p, and s+2≤x≤floor(((d−1)(p+1)(s+p)−1)/((d−1)p−1)). The host capacities s and x reach 767 and 826. Every one of the 140 former exceptional pairs is included. The 37,301 exact ties in the residue test have both sides zero.

| d | Endpoint pairs | Target residues checked |
|---:|---:|---:|
| 4 | 205,428 | 821,712 |
| 5 | 219,348 | 1,096,740 |
| 6 | 192,808 | 1,156,848 |
| 7 | 283,280 | 1,982,960 |
| 8 | 187,499 | 1,499,992 |
| 9 | 252,728 | 2,274,552 |
| 10 | 331,375 | 3,313,750 |
| 11 | 424,812 | 4,672,932 |
| **Total** | **2,097,278** | **16,819,486** |

An independent verifier computed each F by grouped binomial coefficients. For the static slots it used Cᵢ=choose(d−2,i)Fₚ(s)^(d−2−i)Fₚ₊₁(s)^i and the three-term expression D₀Cᵦ+D₁Cᵦ₋₁+D₂Cᵦ₋₂, taking Cᵢ=0 outside the slot range. The program below uses a positioned-slot polynomial recurrence and multiplies the d−2 static factors one by one. An independent mathematical reviewer checked the implication to the root split, including zeros, repeated branches, b=0 and the decrease in the sum of squares. The accepted global proof retains its original checks as a separate replay.

## Replay

## Attribution and scope

Dhruv Soundarapandian instructed and enabled this investigation, chose the unrestricted objective, and specifically directed the team to use d=4 diagnostically. The coordinating AI derived the direct test from those quaternary cases and wrote the positioned-slot checker. The root worker independently implemented the binomial replay, and the carry worker audited its mathematical implication. This is a simplification of the finite low-width segment. The separate arbitrary-depth normalized reduction is still used in the unrestricted proof. No complete Lean verification is claimed.

[Frozen unrestricted proof](https://chatgpt.com/library?file_id=libfile_fde3_f-19948f24c268819188f819b7f325d934_ec5bb7db2284819184b33bcfb6c55c4c&account_id=personal) · [Normalized and interval verification](https://chatgpt.com/space/page_d1685c867f2c81918d2b05c6f0516295)
