# Reproducing the unrestricted theorem

The first clean build of `Dary.finite_even_tree_extremality` at `c9d1bc8a6623fd62427d174da7f64527605b89ef` passed with exit 0. Lean 4.19.0 checked the 1,900 project modules and all 11 transitive axiom reports. The [receipt and complete log](../verification/first-clean) include the exact commands and toolchain. The [public declarations](Dary.lean) cover source counts, greatest density and the direct subset formulation. The frozen [audit](audit/Unrestricted.lean) fixes their mathematical types independently.

Use the environment preparation in the [workflow](../.github/workflows/lean.yml). It pins Lean 4.19.0, mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, and the binary input at `8734ea5f952845dd9e5f48aa14e6ea2bdeb9933e`. From the repository root, with the pinned executable on PATH, `DARY_DEPENDENCY_PATH` set to the mathematics library directories, and the matching binary Git checkout at `$CSW_CHECKOUT`, run:

```sh
python3 formal/audit/clean_build.py Unrestricted --csw "$CSW_CHECKOUT" --out "$NEW_BUILD_DIR"
```

Use a fresh output directory. The driver regenerates the certificate sources from hashed inputs, compiles the project, and checks the actual theorem and its transitive dependencies. For the exact historical build, check out the frozen proof revision first. For the chronological working record see [PROGRESS.md](PROGRESS.md).
