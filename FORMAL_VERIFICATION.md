# Formal verification of balanced leaf-induced patterns

For every pair of positive integers $1 ≤ k ≤ n$ and every rooted full binary tree $T$ with $n$ leaves, the number of $k$-leaf subsets inducing the recursively balanced tree $E_k$ is at most the corresponding number in $E_n$. The relation is a weak inequality. This is Conjecture 1 on page 8 of the authors’ preprint. [Czabarka, Székely and Wagner](https://arxiv.org/pdf/1601.07149v1#page=8)

The audited mathematical baseline is Git commit `23ea589867c01e0f81ec4c3ecfb83b394ae23233`. The Lean source freeze is `281d99386e38dfd0215e9aa281e3e02f008d739b`, tag `csw-lean-proof-v1`. The named core proof first appeared at `79e5d0433c285d126273bc4fe57d12c079956d04`. All three revisions can be recovered from the private history bundle. The theorem's source file has SHA-256 `892cbd057f6718261d98f76972a3446aeeb25633ddc203751a19a17da1098f2d`.

## What Lean checked

```lean
theorem CSW.balanced_extremality (k n : Nat) (hk : 0 < k) (hkn : k ≤ n)
    (T : CSW.Tree) (hT : CSW.leaves T = n) :
    CSW.copies (CSW.evenTree k hk) T ≤
      CSW.copies (CSW.evenTree k hk)
        (CSW.evenTree n (Nat.lt_of_lt_of_le hk hkn))
```

The public umbrella module exports this theorem, the proposition `CSW.finite_even_tree_extremality : CSW.CSWConjecture1`, and the Mathlib expressions `CSW.MathlibInterface.successfulLeafSets_card_le` and `CSW.MathlibInterface.finiteHostMaximum`. The latter takes a finite family of equal-size hosts containing the balanced host and identifies its attained supremum. Applying it to a family consisting of an arbitrary host and the balanced host recovers the original statement. Lean proves the equivalence.

| Question a referee can check | Formal evidence |
| --- | --- |
| What does one occurrence count? | `CSW/Conformance.lean` constructs leaf positions, an exhaustive duplicate-free enumeration of subsets and the induced rooted shape. `mem_copySubsets_iff` identifies exactly the subsets of the right size and shape. `copies_eq_subset_cardinality` relates their number to the count in the theorem. |
| Does left/right order affect the maximum? | `sameShape` permits independent interchanges at every fork. `copies_congr_pattern` and `copies_congr_host` prove invariance in both arguments. `sameShape_evenTree_of_isEven` identifies every recursively balanced representative with the canonical construction. |
| Can the conclusion be stated directly for sets? | `CSW/MathlibInterface.lean` gives inverse maps between masks and Mathlib finite leaf sets. It proves a membership characterization, exact cardinality and the unconditional extremal inequality for those cardinalities. |
| Where is the finite arithmetic used? | `CSW/Certificate.lean` checks a 99 by 9 table and 251 required positive-denominator comparisons by kernel reduction. `CSW/TableFacts.lean` connects this table to actual leaf-subset counts by a proved recurrence. |
| What covers larger sizes? | `CSW/Growth.lean`, `GapBounds.lean` and `RatioErrors.lean` prove the determinant transfer, error bound and uniform positive margin. `Minors.lean` propagates the comparison to arbitrary indices. `Exchange.lean` and `HostInduction.lean` use a four-subtree switch and induction on host size. |
| How is circularity excluded? | In `TargetInduction.lean`, a target of size $k≥4$ can use extremality only for sizes at most `hi k`, the ceiling of $k/2$. Lean verifies this is strictly less than $k$. Targets of sizes 1 through 3 are discharged separately. `Theorem.lean` supplies and closes the last restoration premise of `Assembly.lean`. |
| What changed in the proof during formalization? | `CloneGrowth.lean` bounds growth by cloning one host leaf at a time. A successful old subset admits one lift at every leaf and a second lift at its selected leaves. Summing and applying the already available extremality of the smaller target gives $(n+s)F_s(n)≤nF_s(n+1)$. The sum is indexed by positions, so isomorphic cloned hosts retain their multiplicities. |

## Independent checks and trust

A verifier froze the source interpretation before receiving the first Lean statement. It reconstructed the subset semantics, and later proved extremality for arbitrary recursively even representatives and explicit duplicate-free subset lists. A second verifier independently read the source before receiving the complete proof and audited reproduction. These are separate AI executions in one shared host environment. The freeze chronology, exact candidate hashes, failed controls and referee reports are in the private evidence archive.

Lean 4.19.0 reported exactly `propext`, `Classical.choice` and `Quot.sound` for all four named formulations. These are Lean's standard propositional extensionality, choice and quotient soundness principles. The finite table declarations `witness_step` and `witness_gap` reported no axioms. The proof uses neither a project axiom nor a placeholder or native evaluation axiom. A separate explicit `--trust=0` import passed. The per-module kernel replay covered 999 safe nonpartial declaration records across 19 modules and rejected new safe project axioms. The compiler also emits unsafe implementation records for specialized list operations. The trust audit distinguishes these records from safe axioms and tests every final theorem for reachable unsafe project records. The umbrella adds imports only. All 578 modules in an independently cloned checkout built from source, including 558 upstream modules and the 20 project modules. The trust audit followed the axiom dependencies of all 783 project theorem records. Controls rejected a weaker statement, a missing theorem, a modified certificate and unapproved proof assumptions. The reproducibility instructions also expose the independent source-facing theorem in `audit/SourceInterpretation.lean`.

Lean is pinned to `6caaee842e9495688c1567e78c0e68dbb96942aa` and Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The theorem type specifies the general mathematical deduction. Source correspondence checks its interpretation, dependency pins identify the software, the clean build tests replay, and the previous literature audit addresses priority. Formal verification gives no new evidence of publication priority, human sign-off, or external peer review.
