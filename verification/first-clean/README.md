# First Lean verification of unrestricted d-ary even-tree extremality

The first clean-checkout replay of the frozen proof finished with exit 0 on November 30, 2026 at 11:17 p.m. Pacific. Lean 4.19.0 verified the 1,900 project modules in the unrestricted audit closure and passed all 11 transitive axiom checks. Recovery compiled 720 modules and reused 1,180 modules with verified successful compiler receipts from this same checkout.

The verified source commit is `c9d1bc8a6623fd62427d174da7f64527605b89ef`. Its primary theorem is `Dary.finite_even_tree_extremality` in [formal/Dary.lean](../../formal/Dary.lean). The result covers every arity at least two, every target size from one through the host size, and all admissible rooted trees. Each distinct leaf subset inducing the even target contributes once. The even host attains the maximum, with ties allowed.

The kernel reported precisely `propext`, `Classical.choice`, and `Quot.sound` across 241,729 imported d-ary and binary project theorem records. The count theorem reached 247,262 constants, including all nine required dependencies. These include the finite order and bounded third-block certificate inputs.

The original exit record is [receipt.json](receipt.json). The full unedited [verification log](verification.log) ends with the [final audit](final-audit.log). The log SHA-256 recorded by the driver is `0409feb09ffc099cb4bcc9f5f33f35efbf455560cce86ef0d4f8a223ea8f5583`. [SHA256SUMS](SHA256SUMS) covers the files in this evidence directory.

The independent second clean checkout started on November 30 at 11:17 p.m. Pacific, using a separate mathematics dependency cache and fresh project objects. Its completion is tracked separately from this first-build record.

Dhruv Soundarapandian co-designed the research pipeline and directed the investigation. He proposed the root-partition reduction, chose ternary cases as diagnostics, and directed the pivot to eliminating the cofinite threshold. The project ledger records the specific mathematical derivations, certificate and Lean implementations, and internal AI reviews by the Codex researchers. External human review has a separate status.
