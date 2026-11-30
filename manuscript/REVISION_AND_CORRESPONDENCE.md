# Manuscript revision and Lean correspondence

The manuscript proves the finite inequality for every positive pattern size $k$, every host size $n\ge k$, and every rooted, unordered full binary host of that size. A successful set of leaf positions contributes one copy, including when multiple subsets have the same induced shape. The maximizing host may tie with another shape.

The accepted manuscript remains at `audits/csw-final/public/AUDITED_PROOF.tex` and its companion PDF in baseline `23ea589867c01e0f81ec4c3ecfb83b394ae23233`. The core theorem first appeared at `79e5d0433c285d126273bc4fe57d12c079956d04`. The complete set of core and Mathlib declarations cited in the revision is present at `281d99386e38dfd0215e9aa281e3e02f008d739b` on `formalization/csw-lean4`.

| Manuscript | Lean correspondence |
| --- | --- |
| §§1, 6. Even trees and successful subsets | `Tree.lean` constructs the even host, proves its size and uniqueness up to child swaps, and states `CSW.CSWConjecture1`. In `Conformance.lean`, `CSW.Subsets.copies_eq_subset_cardinality` identifies the semantic count with a duplicate-free list of successful masks. `copies_congr_host` and `copies_congr_pattern` remove the arbitrary child ordering. |
| §§1–2. Recurrence and switch | In `Counting.lean`, `CSW.copies_fork_fork` counts the two possible orientations once each when they are distinct. `CSW.Exchange.switch`, `optimal_of_compatible` and `optimal_of_minors` handle the four grandchildren, host induction and smaller-target hypotheses. |
| §3. Deletion, expansion and cloning | `CSW.deletion_average`, `full_lift` and `partial_lift` give (2)–(3). The revision replaces the previous odd/even induction for (4) with a double count indexed by the one cloned leaf. `CSW.Clone.lower_total` proves the same indexed bound for arbitrary hosts and patterns by recursion. `CSW.clone_lower_growth` uses smaller-target extremality only at host size $n+1$. |
| §§4–5. Controlled error, gap and signs | `CSW.Growth.crossing_gap`, `crossing_gap_error`, and `uniform` establish the transfer and its positive reserve. `gap` uses natural subtraction and denominator `max A 1`. On positive support a positive clipped numerator forces $A>B$, as proved by `positive_adjacent_of_gap`. `CSW.Minors.all_adjacent_of_large` handles the remaining strip and `arbitrary_minors` extends to all ordered pairs. |
| §6. Finite base | In `Certificate.lean`, `witness_step` checks the recurrence and boundary values on all 891 stored cells. `witness_gap` checks a positive denominator and the integer half-gap obligation at all 251 pairs. Both use kernel reduction via `by decide`. `agree` and `CSW.F_step` identify the stored cells with semantic counts. `CSW.seed_certificate` supplies the actual base lemma. |
| §7. Unrestricted conclusion | `CSW.finite_even_tree_extremality` and its expanded form `CSW.balanced_extremality` prove the published comparison. `CSW.MathlibInterface.successfulLeafSets_card_le` gives the Mathlib finite-subset cardinality inequality, and `CSW.MathlibInterface.finiteHostMaximum` gives the equivalent finite-family maximum. All four print exactly `propext`, `Classical.choice` and `Quot.sound`. |

The original statement was independently specified before the proof translation. The frozen statement and review criteria are under `formalization/research/source-first/`. The independent cloning assessment is `clone-growth-review.md` in that directory. The core proof uses the bundled Lean 4.19.0 library. The finite-set interface additionally imports Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

A clean checkout of the cited proof revision rebuilt all 558 required external modules and 20 project modules. The transitive-axiom audit covered all 783 project theorem records, including the four public statements. The manuscript reviewed at that revision was compared directly against this proof by a different AI contributor. Its scope and findings are recorded in `formalization/research/publication/independent-review.md`.

Dhruv Soundarapandian co-designed the workflow, selected the conjecture, directed the research, and required and authorized the formalization. Codex and its AI research agents derived the proofs and code, wrote the manuscript, and performed separately initialized reviews. Dhruv Soundarapandian personally reviewed the proof and agrees with its results. The revised title page and PDF metadata name him as author. External professional review remains pending.

## Replaying the Lean proof

The command on page 7 assumes that the executable on the path is the Lean 4.19.0 release binary. For an elan-managed installation, the project README gives the full audit command using the actual compiler path. Run it from the directory containing the pinned toolchain file, using Python 3.11 or newer and a new output directory.

```sh
python3 verify.py --lean "$(elan which lean)" --out ../csw-clean-build --jobs 4
```

## Building the manuscript

Run the following from `manuscript/` with Tectonic 0.17.0 and its populated resource cache.

```sh
tectonic --only-cached --keep-logs CSW_Lean_Verified.tex
```

The single TeX file contains the diagram and bibliography. It uses the standard AMS article class, AMS math and symbol packages, Hyperref and Latin Modern. A complete TeX Live installation with those packages and Latin Modern OpenType fonts provides the components for `xelatex CSW_Lean_Verified.tex` run twice. The source includes a pdfLaTeX font fallback. Only the Tectonic build was exercised on this host. The typesetting logs, seven-page rendering check and file hashes are under `formalization/research/publication/`.
