# Rebuild and audit the finite CSW theorem

Use Python 3.11 or later and Lean 4.19.0. The production source commit is `281d99386e38dfd0215e9aa281e3e02f008d739b`. The four exported theorems are available through `import CSW`. The proof of the two primary statements uses Lean's bundled libraries. The finite-set cardinality and finite-maximum statements also use Mathlib.

## Offline build from source

Start in the project's `formalization` directory. Set `lean_bin` to the absolute path to the executable in a Lean 4.19.0 installation. With Elan, run `elan which lean` in this directory to obtain it. The audit requires access to the release's entire installation, including its standard library. Pick two output paths that do not yet exist.

```sh
lean_bin="$(elan which lean)"
python3 reproducibility/build.py --project . --lean "$lean_bin" --out /tmp/csw-clean --jobs 4
python3 reproducibility/audit.py --project . --lean "$lean_bin" --build /tmp/csw-clean --out /tmp/csw-audit
```

For a core-only build, use `--core` and another empty output path. The separate trust checker then accepts the two primary names.

```sh
python3 reproducibility/build.py --core --project . --lean "$lean_bin" --out /tmp/csw-core
PATH="$(dirname "$lean_bin"):$PATH" LEAN_PATH=/tmp/csw-core/lib "$lean_bin" -j1 -s40000 \
  --run reproducibility/CheckTrust.lean CSW.Theorem \
  CSW.finite_even_tree_extremality CSW.balanced_extremality
```

The source archive contains the 558 third-party Lean modules needed by the project's actual imports, the applicable licenses, and three ProofWidgets JavaScript resources embedded as text by `include_str`. Its SHA-256 is `330c8993900a322385bdc873be3fde1e99b8d71a71359fdea0e5a903c04ed437`. Each upstream Lean file, license, and original widget source is checked against its Git blob. For each path, the verifier hashes every ancestor tree and reconstructs the raw commit hash recorded by the project's Lake manifest. All eight packages represented in the import closure are checked. The manifest also pins Cli, which the theorem does not import.

The three generated widget resources have separately locked SHA-256 digests. Their original TypeScript files and configuration are in the archive. The recorded local build used esbuild 0.28.0, browser ESM output, automatic JSX and the upstream external React/infoview modules. The normal ProofWidgets release uses its own Rollup build. These assets provide UI text embedded in the upstream Lean modules. The offline procedure uses the supplied text verbatim.

The build invokes Lean's import parser for each source and compiles the resulting dependency graph into a newly created directory. Every project file is included in a full build. The subprocess environment points `LEAN_PATH` only to the fresh output, with the pinned compiler's bundled libraries found through its installation. Pre-existing project and Mathlib objects are excluded. Project warnings are fatal. The build records each command, dependency edge, source SHA-256, output SHA-256 and compiler exit code in `build.json`. File digests identify the particular build. Successful type checking and the verified declarations are the cross-platform acceptance criteria.

The audit imports the newly built modules with persistent environment extensions disabled and inspects Lean's checked declarations. It verifies the four endpoint names, their fully quantified consumer types, and the transitive axiom sets of the endpoints and the union of project theorem records. It also checks for safe project axiom declarations and reachable project unsafe/partial constants. It exercises successful examples and intentional failures, including a tampered seed and a repacked archive with a changed Lean source. Its machine-readable receipt is `audit.json`, next to individual command logs.

## Standard Lake build with remote upstream checkouts

This alternative uses the original project configuration, the checked-in Lake manifest, Git, an installed Lean 4.19.0 toolchain on PATH, and npm for ProofWidgets. It needs network access to public repositories and npm packages. Start from a clean private checkout with no `.lake` directory. A locally accessible Git repository can supply the private commit.

```sh
git clone --no-local --no-checkout /path/to/private/math-pipeline /tmp/csw-checkout
git -C /tmp/csw-checkout checkout --detach 281d99386e38dfd0215e9aa281e3e02f008d739b
cd /tmp/csw-checkout/formalization
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake --no-cache env true
lake -d .lake/packages/proofwidgets --no-cache build widgetJsAll
lake --no-cache build CSW
```

The initial environment command materializes the manifest's pinned upstream checkouts. Building the JavaScript target from its own package first allows npm to produce its release assets before Mathlib applies the upstream `errorOnBuild` setting to ProofWidgets. From the package root, `lake env lean` can elaborate the independent statement check and run `CheckTrust.lean`; copy the review tools into this checkout if auditing the production commit alone. For example:

```sh
lake env lean /absolute/path/to/reproducibility/Statement.lean
lake env lean -j1 -s40000 --run /absolute/path/to/reproducibility/CheckTrust.lean CSW \
  CSW.finite_even_tree_extremality CSW.balanced_extremality \
  CSW.MathlibInterface.successfulLeafSets_card_le CSW.MathlibInterface.finiteHostMaximum
```

The recorded clean audit used the offline build above. Shell DNS blocked remote Git fetches on its host, so the online Lake commands are instructions for a networked environment. Original upstream configurations and the release's options are available in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/lakefile.lean), [ProofWidgets](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/lakefile.lean) and [Lean 4.19.0](https://github.com/leanprover/lean4/tree/v4.19.0).
