# Source interpretation for independent review X

Audace A. V. Dossou-Olory and Stephan Wagner, *Further results on the inducibility of d-ary trees*, Australasian Journal of Combinatorics 81(1) (2021), 1–24. Conjecture 1.1 is on printed p. 5. The host and leaf-induced copy definitions are on pp. 1–2, the fixed-size maximum is equation (3) on p. 3, and the recursive pattern definition and Figure 2 are on p. 4. [Journal PDF](https://ajc.maths.uq.edu.au/pdf/81/ajc_v81_p001.pdf)

## Objects and conventions

For an integer d ≥ 2, a host is a finite rooted tree, with every internal vertex having an integer number of children between 2 and d inclusive. The root may be a leaf. Tree size counts leaves. Sibling order is irrelevant. Rooted isomorphism of the resulting shapes, with no leaf labels, determines a match. A choice of k distinct leaves counts once regardless of symmetry. The rooted connecting subtree starts at the lowest common ancestor of the selection. Suppressing all unary vertices yields the induced shape. For k = 1 the induced tree is that leaf.

Write E(m) for the even d-ary tree on m leaves at this fixed d. E(1) is a leaf, as shown in Fig. 2 and required by the prohibition on unary vertices. For 2 ≤ m ≤ d, E(m) is the rooted m-leaf star. For m > d, write m = ds + b with 0 ≤ b < d. E(m) has a root with d − b children carrying E(s) and b children carrying E(s+1). This definition applies both to the pattern and to the comparison host, with the same value of d. The source imposes no requirement that each internal vertex have exactly d children.

## Quantifiers and negation

Fix any integers d ≥ 2 and k ≥ 1. For every integer n ≥ k and every d-ary T on n leaves, Conjecture 1.1 asserts

    c(E(k), T) ≤ c(E(k), E(n)).

Here c is the integer count of k-leaf subsets inducing the specified pattern. For n ≥ k the positive common denominator binomial(n,k) makes this exactly equivalent to the paper's finite-density equality. Since E(n) is an eligible host itself, an equality tie with another tree is compatible with the conjecture, and uniqueness of an optimizer is unnecessary. The precise negation is the existence of integers d ≥ 2 and 1 ≤ k ≤ n and an eligible n-leaf tree T for which the displayed inequality is strictly reversed. A single such strict inequality suffices, even without the global maximum or a classification of maximizers.

The paper literally quantifies n ≥ 1 in its density formulation. For n < k, the displayed definition of density on p. 2 has denominator zero and assigns no convention. The count version, independently supported by the motivating sentence on p. 4, covers n < k trivially because all counts are zero. The mathematically defined density cases have n ≥ k. This domain issue cannot supply a finite strict witness. For n = k the comparison host realizes the sole subset, and for k = 1 every host has n copies.

The source labels the finite assertion a conjecture, with evidence from small cases. Theorem 1.2 gives the limiting inducibility for the even pattern. Neither its limit nor the subsequent rate result for strictly d-ary hosts asserts the finite extremal equality. Lemma 2.1, p. 6, gives an exact finite counting recurrence with one term per distinct assignment of pattern branch shapes to host branches. It counts all copies confined to a host branch as well as copies meeting the root. The paper supplies neither a general finite proof nor a strict counterexample to Conjecture 1.1.

Only the source and assigned verifier instructions were consulted for this interpretation. No candidate was supplied in the source packet.
