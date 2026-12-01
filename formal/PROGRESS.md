# Unrestricted verification, December 1, 2026

Both independent clean checkouts of the frozen theorem passed with exit 0. Each verified 1,900 project modules, accepted all 11 transitive axiom checks, and found the nine required dependencies. The two clean receipts and the hosted kernel run supersede the intermediate statuses in the historical record below. [First clean checkout](../verification/first-clean/) · [Second clean checkout](../verification/second-clean/) · [Hosted kernel verification](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46579095689)

## Historical formalization notes

# Unrestricted Lean formalization

The fixed acceptance statement in `audit/Unrestricted.lean` quantifies over every arity at least two, every positive target width, every host size at least that width, and every source tree of the stated size satisfying the recursive arity predicate. Copies count subsets of distinct leaf positions whose suppressed induced tree has the same unordered rooted shape as the target. The final top-level declaration is pending.

| Kernel-checked component | Scope and qualification |
| --- | --- |
| Binary input, star, and cherry blocks | Actual extremality for all binary hosts, and for every arity at least three through target width twice the arity |
| Root reduction and induction | Equivalence with the padded partition problem, lexicographic descent, and the direct-or-improve alternative at each pair of extremes |
| Far partitions and vanishing crossings | Actual-score comparison at every root satisfying the explicit cutoff, and every root with an undersupported slot |
| Local mixed determinants and curvature payment | Every arity at least three and every earlier supported width under strict smaller-target hypotheses |
| Growth, grafts, and digit localization | Source clone/deletion and rounded dilation, factorial and geometric bounds, multi-level localization and uniform rational perturbation bounds |
| Normalized and small-region corner tables | Both corner tables check over the actual count profile. RootCompact.normalized_step proves their relevant normalized root alternatives at all depths, and CertLowCoverage.other_low_verified closes every small-width case for arities 4 through 11 |
| All arities at least 61 | `Audit.cofinite` proves the literal source count bound at every target and host size, with only the three standard axioms. For 12 through 60 the remaining prerequisite at this checkpoint is the bounded third-block certificate. |
| Arity 4 through 11 | The exact leaf-subset inequality for every positive target width and every host size also passes its transitive axiom audit (intermediate-source.lean). |
| Source translation | Equivalence of the leaf-subset count inequality and greatest attainable rational density in the source domain |

The baseline for discovery is commit `0c0cff874213ae32c5f6d827b18b3248b24bf991`. Its review receipts and proofs are preserved. The ternary local repair has an additional source-first review in `runs/dary/formal-review`. Two clean, independent checkouts of revision `f974afe1c58395c44983e3eee7dce1a3b7f3fd34` rebuilt all 69 modules in the scoped audit and passed eight transitive axiom checks. Their logs are in `runs/dary/formal-review/lean-resume`. The independent review of the final compiled theorem, complete axiom audit, two clean unrestricted builds and publication artifacts await that theorem. Logs for partial checks record the exact checked revision and declarations.

Dhruv Soundarapandian chose the target and strategy, authorized the research windows and instructed the team to reconstruct and reuse the CSW pipeline. The formalization, repaired local arguments, proof generators and internal AI reviews were carried out by the coordinating and worker AI agents. The owner’s strategy and authorization enabled this work. The discovery record retains the provenance of the individual mathematical arguments.
