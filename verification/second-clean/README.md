# Second independent clean-checkout verification

The second clean source checkout passed with exit **0**. It verified all **1,900** project modules for the unrestricted theorem at `c9d1bc8a6623fd62427d174da7f64527605b89ef`. The pinned binary input is `8734ea5f952845dd9e5f48aa14e6ea2bdeb9933e`. The compiler identified itself as `Lean (version 4.19.0, arm64-apple-darwin25.4.0, Release)`. The final successful attempt ran from 2026-12-01 15:46:28 UTC to 2026-12-01 16:30:17 UTC.

The final invocation compiled 776 modules and validated 1,124 successful module outputs preserved from earlier invocations **in this second checkout**. Every project object originated in this checkout. The stored source, imported-object, environment and output hashes controlled reuse. The joint check verified clean, pinned checkouts and distinct filesystem objects for all 1,900 corresponding outputs in the two builds. The builds used separately populated mathlib object directories. They shared the same native Lean compiler, kernel and standard library. The second external cache had 764 modules at the pinned revisions.

Both local audits recorded 241,729 imported project theorem records. From `Dary.finite_even_tree_extremality`, the first run reached 247,262 constants and the second 247,251. The 11 queried transitive axiom sets and all nine required proof dependencies agreed. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Record | What it establishes |
|---|---|
| [Successful receipt](receipt.json) and [complete log](verification.log) | Exact command, environment, start and finish times, zero exit, source cleanliness, final object and log hashes |
| [Final audit excerpt](final-audit.log) | Required declarations, theorem inventory and axiom reports from the successful log |
| [Joint verification](final-verification.json) | First and second build results, Git revisions, direct axiom queries, agreement on all nine required dependencies and separate external caches |
| [1,900 raw module receipts](module-receipts.zip) and [original module manifest](module-manifest.json) | Per-module compiler exit, arguments, frozen checkout, source, direct imports and output hashes |
| [Previous logs and exact supervisors](earlier-attempts-and-drivers.zip) | Earlier attempts on this checkout, certificate materialization, `run.py`, `serial_lean.py` and the joint validation script |
| [GitHub Actions record](hosted-CI.md) | Hosted Linux verification, independently of the two native Mac builds |
| [SHA-256 manifest](SHA256SUMS) and [portable consistency checker](check.py) | Verify the distributed records with `python3 -B check.py` from this directory |

The exact launch was `python3 -B work/second/run.py` from the campaign workspace. `receipt.json` preserves the full subprocess argument array, working directory, environment, frozen driver hash and wrapper hash. The wrapper invoked Lean with one thread. The frozen driver's sole in-memory update allowed an existing checkout-local output directory. A fresh build can use the frozen `formal/audit/replay_clean.py` from the theorem repository and an empty output location.

## Earlier attempts

| Log file in the provenance ZIP | Distinct compiler start lines | Whole-run exit record |
|---|---:|---|
| `attempt-20261201T071725Z-364622ea.log` | 1,073 | no terminal receipt |
| `attempt-20261201T082718Z-894e9c37.log` | 1,125 | no terminal receipt |

Each earlier log records an invocation on this checkout. A module could finish and get an individual receipt before its enclosing run stopped. Only the final invocation supplies the successful end-to-end exit in this package.

The export rehashed every second-build source, output and direct imported object against its raw compiler record and checked 3,819 distinct input/output paths. It also compared the Git revisions, cleanliness, generated-source manifest and every corresponding output file identity with the first checkout. The final second-build object SHA-256 is `2bdc552bb63ee791f4410fa2e2b4aeacaaceaa463a0b4d7703f26bddb33cc647`, and its complete log SHA-256 is `3f1e31b55311be20db224de6f70f2514252436aea73a555a2315011c1d9a2800`. No external human peer review is recorded here.

## Cross-checkout object comparison

All 1,900 source-file SHA-256 values and all 1,900 sets of named direct imports agree between the builds. The compiled outputs match byte-for-byte for 1,754 modules, including the final `Dary.olean`. There are 146 differing intermediate outputs. The immediate imported-object digests agree for 1,729 modules. Seven differing outputs have equal source and immediate-import digests. The evidence does not assign the remaining byte differences to a single cause. The independent caches and compiler records for each checkout are preserved separately. Each checkout's object bytes passed its own recorded source and dependency checks. [Module-by-module comparison](object-comparison.json)


The per-module size and hygienic-name comparison covers all 146 differing intermediate objects. All 1,695 generated certificate objects, 18 CSW objects, and `Dary.olean` match byte for byte. All 146 differences occur among static Dary modules. For `Dary.LeafPair`, four changed 64-bit words were traced to two generated binder names and their two cached hashes. That sample does not account for the other 145 differences. [Object detail](olean-byte-comparison.json) · [Read-only inspection script](compare_object_metadata.py)

The two kernel traversals shared 246,843 origin-module/name pairs. All 240,348 Dary, 681 CSW and 3,205 Init pairs match. The first traversal has 419 additional names (377 Mathlib, 42 Batteries). The second has 408 additional names (369 Mathlib, 39 Batteries). This compares reachable declaration **names and origin modules**. Equality of declaration bodies does not follow from a name match. The downloadable ZIP includes both raw full name tables and exit receipts, both lists of differences with explicit package and module names, the Lean exporter, and the joint validator's diagnostic. [Reachable names and exact differences](reachable-names.zip)
