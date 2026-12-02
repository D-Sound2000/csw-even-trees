# Postreview work from the third research window

The accepted unrestricted mathematical proof was frozen at `0c0cff874213ae32c5f6d827b18b3248b24bf991`. Three independent source-first AI review verdicts were committed at `3a3a83cebef0ba44538704606463b6a9e5f94044`. The source count inequality holds for every d ≥ 2 and every admissible target and host. The formal verification effort has separate status.

## Compact exact verification

Run `node runs/dary/W3/postreview/compact-dary.cjs` from the repository root. The program discovers interval endpoints by grouped binomial coefficients and checks every underlying comparison with a separately implemented marked-slot dynamic program. Compare its output to `compact-result.json`. This covers 3,667,329 pairs and 1,680 special endpoint evaluations.

| Regime | Intervals | Original rows | Cells | Exceptional pairs |
|---|---:|---:|---:|---:|
| Low widths | 1,185 | 64,308 | 2,097,278 | 140 |
| Normalized widths | 1,000 | 68,149 | 1,570,051 | 0 |

At arities four through eleven the intervals cover the same exact finite domains as in the frozen proof. A separate computation found 141 intervals for the 75,538 scaled ternary cells. The original proof retains its frozen certificates.

## Analytic simplification

`analytic-local.md` gives a coefficientwise induction for every d ≥ 3, conditional on predecessor extremality and the transfer and counting lemmas stated there. It replaces the finite local ternary seed checks. The outer root-partition and adjacent-width ratio arguments remain separate steps.

Dhruv Soundarapandian chose the target, suggested the root-partition reduction, commissioned and enabled the pipeline, and directed this window toward uniform arity. The AI team derived and checked the new mathematics. External peer review, human review of this theorem, formal verification and priority are recorded independently.

## Replays after the first preservation snapshot

Run `node runs/dary/W3/postreview/verify-postreview.cjs` from a checkout containing this supplement. It runs the compact interval certificate, both direct LOW implementations, the inherited-and-reduced TP2 checks, and the generated Lean source's arithmetic and coverage checks. It leaves the file tree untouched.

The direct LOW comparison now replaces all older unscaled alternatives on the complete finite domain. See `reader-guide.md` for the root recurrence, two literal enumeration examples and the division between the analytical and finite arguments. The predicate and source-first numerical review for the inherited determinant are recorded in `review-direct-tp2.md`. `certificate/sparse/BUILD.md` records the separate kernel compilation and axiom-audit procedure. The donated source transcriptions retain their pre-outage status as described in `recovery/README.md`.
