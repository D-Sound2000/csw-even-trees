# Source interpretation for verifier Y

Independently read A. A. V. Dossou-Olory and S. Wagner, *Further results on the inducibility of d-ary trees*, Australasian Journal of Combinatorics 81 (2021), 1–24, from [the primary source](../../../../sources/paper.pdf). Pages 1–2 define the host trees, induced copies and their density. Page 3, equation (3), defines the finite maximum. Page 4 and Figure 2 define the even trees. Page 5 states Conjecture 1.1.

For each integer d ≥ 2, each integer k ≥ 1, each integer n ≥ k and each finite rooted d-ary tree T on n leaves, the conjecture asserts

`c(E_k^d,T) ≤ c(E_k^d,E_n^d)`.

All internal vertices, including the root when internal, have from 2 to d children. The rooted shapes disregard child order. Each distinct k-element subset of the host leaves counts exactly once if its smallest connecting subtree, rooted at the most recent common ancestor and with unary vertices suppressed, is rooted-isomorphic to the pattern. For k = 1 this yields one leaf. For fixed n and k the common positive density denominator is binomial(n,k), yielding the count comparison above. The tree E_n^d belongs to the comparison class, so a weak upper bound suffices, including ties.

Set E_1^d to the single vertex, consistent with Figure 2 and the arity condition. For 2 ≤ m ≤ d, E_m^d is the m-leaf star. For m = ds+b > d, 0 ≤ b < d, its root has d−b copies of E_s^d and b copies of E_(s+1)^d as its branches. The source prints “every n ≥ 1,” including n < k where its density definition divides by zero. The counts then both vanish. Neither the nontrivial count interpretation nor its disproof depends on choosing a convention for those undefined densities.

The precise finite negation is existence of d ≥ 2, n ≥ k ≥ 1 and an admissible n-leaf host T satisfying the strict reverse count inequality. A proof for a restricted family of arities, patterns or sizes proves only that restriction unless there is also a valid reduction. A limit inequality or limit equality does not imply the conjecture for each finite n. The paper itself states the limiting assertion immediately after Conjecture 1.1 and presents the finite assertion as conjectural.

This reading was prepared before inspecting a candidate or any discovery work.
