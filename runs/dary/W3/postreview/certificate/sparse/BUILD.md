# Generated arithmetic in Lean 4.19.0

The following steps are a prepared compiler replay. They have not run on the disconnected workstation.

1. Generate or validate the arithmetic with `node tp2-sparse.cjs fixtures.json`.
2. Run `node tp2-coverage-audit.cjs fixtures.json` to cross-check the emitted integer expressions and finite coverage.
3. Run `node split-modules.cjs fixtures.json NEW-SOURCE-DIR`. This generates 199 dependency-ordered modules, including the original 29 module entry points. Their 43,006 theorem declarations are compared byte for byte to the unpartitioned declarations. Each new chunk has at most 256 declarations.
4. Use the pinned project Lean toolchain and the prebuilt project and Mathlib olean search paths. Run `python3 build-generated.py NEW-SOURCE-DIR NEW-OUTPUT-DIR --lean /path/to/lean --dependency-path /path/to/project-oleans:/path/to/mathlib-oleans`. The runner compiles one module per process. The per-process memory and time settings are adjustable. If a bound fires it records no verification receipt.
5. The runner requests the axioms of the complete finite residual theorem and all 1,535 normalized endpoint facts. A successful future run will report only this arithmetic layer. The full numerical induction and source-level unrestricted theorem still need formal proof and a separate complete audit.

The additional analytical drafts `TP2Cutoff.lean`, `TP2Source.lean` and `TP2SourceComplete.lean` are separate from these generated modules. Their intended project import paths are `Dary.TP2Cutoff`, `Dary.TP2Source` and `Dary.TP2SourceComplete`. They also need the source deletion and clone proof modules and the generated `Dary.SparseTP`.
