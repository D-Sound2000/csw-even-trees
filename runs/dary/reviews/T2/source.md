# Source interpretation, before receipt of the candidate

Dossou-Olory and Wagner, *Further results on the inducibility of d-ary trees*, Australasian Journal of Combinatorics 81(1) (2021), 1–24. [Primary source, Conjecture 1.1, p. 5](../../../../sources/paper.pdf#page=5).

A host is a finite rooted tree on exactly n leaves, with 2 through d children at every nonleaf. There is no plane ordering of the children and isomorphisms preserve the root. A one-vertex tree is allowed. For a nonempty subset of leaves, take their minimal connecting subtree rooted at their most recent common ancestor, and suppress every unary vertex. Each k-element subset inducing the given rooted isomorphism type D contributes one to c(D,T), irrespective of embeddings or symmetries. For n ≥ k the density is this count divided by the positive integer binomial(n,k). [Definitions, pp. 1–2](../../../../sources/paper.pdf#page=1).

Write E(m) for the even d-ary tree on m leaves at a fixed d. E(1) is the single leaf (Figure 2 and the no-unary condition). For 2 ≤ m ≤ d it is the m-leaf star. For m > d write m = dq+r, 0 ≤ r < d. Its root has d−r children of type E(q) and r of type E(q+1). This is a recursive condition at every vertex of the specified target and benchmark. It places no balance requirement on competitors. [Definition and Figure 2, p. 4](../../../../sources/paper.pdf#page=4).

For every integer d ≥ 2 and k ≥ 1, for each n ≥ k and every d-ary T on n leaves,
    
    c(E(k),T) ≤ c(E(k),E(n)).

The even tree is itself admissible, so this is equivalent to the stated equality between the maximum finite density I_d(E(k);n) and the density in E(n). Equality permits ties. Its negation is a choice of these integers and an admissible host T giving a strictly larger count than E(n). The source prints “every n ≥ 1”; if 1 ≤ n < k, both counts are zero, and the printed density formula is 0/0. The all-n count formulation is meaningful and automatic there. [Equation (3), p. 3](../../../../sources/paper.pdf#page=3); [conjecture and Theorem 1.2, p. 5](../../../../sources/paper.pdf#page=5).

The paper proves the limiting inducibility formula in Theorem 1.2, and states the unrestricted finite extremal assertion as a conjecture. General asymptotic optimality or an extremum taken only among strictly d-ary trees does not establish the assertion for all finite hosts. Lemma 2.1 gives a finite copy-count recursion by splitting subsets among branches, with empty branches available as bookkeeping. [Lemma 2.1, p. 6](../../../../sources/paper.pdf#page=6).
