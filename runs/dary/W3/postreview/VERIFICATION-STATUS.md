# Independent verification status at the end of the third window

## Mathematical result

For every integer d≥2, every 1≤k≤n and every rooted n-leaf tree T with between 2 and d children at each internal vertex, the number of leaf subsets inducing E_k^d in T is at most the corresponding number in E_n^d. Dividing by choose(n,k) gives the original finite maximum-density statement. The count inequality also holds for n<k because both counts vanish. Maximizers may tie.

The frozen all-arity mathematical candidate has Git ID `0c0cff874213ae32c5f6d827b18b3248b24bf991`. Three fresh, source-first internal AI reviewers accepted it. Their verdicts were preserved at `3a3a83cebef0ba44538704606463b6a9e5f94044`. The mathematical replay ran from clean Git checkouts; the full independent post-acceptance run returned success. All three full-target resolution gates passed. No Lean certificate for the entire d-ary theorem is included. Human mathematical review, external peer review and priority remain separate.

## Proof dependencies for a human or kernel reviewer

| Obligation | Mathematical evidence | Formalization status reported in this window |
|---|---|---|
| Source definition, canonical even trees, subset count and unary suppression | Original paper, literal counter and root reduction | Concrete tree model, even-tree construction, restriction size and singleton count compiled |
| Root recurrence, repeated target branches, missing host branches | Root reduction and marked-slot recurrence | `Root.copies_node_split`, `Root.finiteExtremality_iff_partitions` and `Root.copies_even_eq_evenCount` compiled |
| Prior-width cloning, deletion and far-root domination | Incidence identities, growth, pure lift and absorption | Cloning theorem compiled. General deletion and its complete connection to the numerical bound await kernel verification |
| Strong/weak neighboring-width determinant | Inherited corrected proof, integer tables and reduction in this supplement | Conditional cutoff and source-level call sites drafted. Source for the 13,246 residual cells generated; exact arithmetic and coverage independently checked |
| Noncarry and mixed-carry local determinant and within-child payment | Original local induction; replacement analytic seed/carry argument reviewed as a supplement | Seven carry modules compiled at the indicated scope, including conditional restoration in d≥4. Actual-profile propagation through every residue and all local seeds still require integration |
| Ternary proof and large-arity root comparison | Replayed and independently accepted ternary and cofinite results, plus the sharpened outer estimate at d≥12 | Prior binary theorem needs an explicit compatible import or representation bridge; ternary and arity-uniform root arguments still need full kernel proofs |
| Every terminal cell at arbitrary depth, including signed errors and zeros | Normalization proof, 184 digit/arity pairs, exact terminal checks, affine patch in the frozen evidence | Sparse count tables and endpoint proofs generated. General error propagation, interior coverage and all cases of the root comparison still require a kernel-level connection |
| Final statement and clean release | Three source-first verdicts and reproducible mathematical checker | The unrestricted Lean theorem, whole-theorem axiom audit, and two complete clean builds remain outstanding |

The documented `Root.finiteExtremality_iff_partitions` is a proof of equivalence. The universal integer partition inequality is the implication still needed to close that Lean theorem. The compiled count-to-table identification concerns true leaf-subset counts. A check of the source inventory or of an individual numeric module cannot close the global induction.

One global reviewer identified a tally convention. Counting classifications by grouped rows gives 157,309 / 538,013 / 63,852 / 810,877, while giving each atomic cell its first applicable test gives 157,309 / 538,013 / 69,025 / 805,704. The same 5,173 cells change category. Both counts exhaust all 1,570,051 cells, and independent individual checks passed.

## Contributors

Dhruv Soundarapandian selected and authorized the conjecture, proposed the balanced-root reduction for investigation, approved the ternary pivot and then instructed the team to prioritize removing the cofinite threshold. His direction to use d=4 diagnostically enabled the follow-up direct LOW comparison. The analytical inequalities, proof construction, software, certificate runs and source-first AI verdicts have their respective AI roles recorded in the original archive. This project records neither human signoff on the new unrestricted theorem nor external review.

## Source and recovery

The main archive includes the manuscript, computational certificates, mathematical dependencies, Git history, reviewer reports and resolution checks. `git clone dary-history.bundle dary-research` followed inside that clone by `python3 verify_unrestricted.py --full --independent` reproduces the original mathematical verification. The postreview development received a separate portable Git history because the desktop was disconnected. Kernel build success has been credited only to modules for which a local compiler returned successfully before that disconnection.
