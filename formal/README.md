# Lean verification status

The unrestricted computer-assisted mathematical proof has passed three independent source-first AI reviews. The separately formalized CSW theorem covers the binary case. Formalization of the new d-ary proof is in progress. A compiled declaration for the unrestricted theorem on actual leaf subsets has not yet been produced.

The development uses Lean 4.19.0, with the mathlib commit pinned in lakefile.toml. The portable package uses Lake. For a prepared read-only dependency cache, build_local.py takes DARY_LEAN and DARY_DEPENDENCY_PATH and always compiles local sources to the chosen output directory.

The formalization ledger in [PROGRESS.md](PROGRESS.md) records verified scopes and outstanding obligations.
