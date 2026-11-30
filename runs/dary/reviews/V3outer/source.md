# Source interpretation, V3outer

Dossou-Olory and Wagner, “Further results on the inducibility of d-ary trees,” Australasian Journal of Combinatorics 81(1) (2021), 1–24. Primary source: sources/paper.pdf, pp. 1–2 (tree, induction and density), p. 3 Eq. (3) (finite maximum), p. 4 (even-tree recursion and count interpretation), p. 5 (Conjecture 1.1 and Theorem 1.2).

Every internal vertex of a finite rooted d-ary tree has 2 through d children. The host ranges over all such trees, with arbitrary arrangements of branching degrees; the strictly d-ary family is a distinct definition. Children carry no ordering in rooted isomorphism. An n-leaf host has n leaves, not n vertices. For k selected distinct leaves, take their minimal connecting subtree, root at their most recent common ancestor, and suppress vertices with one child. Count distinct k-element leaf subsets inducing the given rooted isomorphism type, without further embedding multiplicities.

E_1^d is the one-vertex tree (p. 4 Fig. 2, consistent with the absence of unary vertices). E_k^d for 2 <= k <= d is the k-leaf star. For k > d, write k=ds+b, 0 <= b < d, and join d-b copies of E_s^d and b copies of E_(s+1)^d under one new root.

For each pair of integers d >= 2 and k >= 1, for every integer n >= k and every d-ary host T with n leaves, Conjecture 1.1 asserts c(E_k^d,T) <= c(E_k^d,E_n^d). Equivalently the finite maximum I_d(E_k^d;n) equals gamma(E_k^d,E_n^d), because the latter is admissible and the denominator binom(n,k) is positive and common to all hosts. Equality can occur for multiple hosts.

The printed display on p. 5 quantifies over n >= 1. For 1 <= n < k the printed density quotient is 0/0, with no density convention stated in its definition. The preceding p. 4 copy-count formulation gives equality of zero counts there; this domain issue cannot supply a substantive counterexample.

The precise substantive negation is existence of integers d >= 2, 1 <= k <= n and one finite n-leaf d-ary tree T for which c(E_k^d,T) strictly exceeds c(E_k^d,E_n^d). A tie, an asymptotic bound or a strictly d-ary-only proof cannot settle the full claim. Theorem 1.2 concerns the limiting inducibility, not finite optimality. The primary source presents the finite claim as a conjecture.
