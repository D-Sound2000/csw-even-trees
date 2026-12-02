# Balanced leaf-induced patterns in finite binary trees

This page documents the binary proof imported for $d=2$ in the [main d-ary proof](README.md). The [binary citation record](https://github.com/D-Sound2000/csw-even-trees/blob/8734ea5f952845dd9e5f48aa14e6ea2bdeb9933e/CITATION.cff) is available at the pinned binary revision.

[![Lean verification](https://github.com/D-Sound2000/csw-even-trees/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/D-Sound2000/csw-even-trees/actions/workflows/verify.yml)
[![Lean version](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fraw.githubusercontent.com%2FD-Sound2000%2Fcsw-even-trees%2Fmain%2Freproducibility%2Ftoolchain-version.json&query=%24.version&label=Lean)](lean-toolchain)
[![License](https://img.shields.io/github/license/D-Sound2000/csw-even-trees)](LICENSE)
[![Latest release](https://img.shields.io/github/v/release/D-Sound2000/csw-even-trees)](https://github.com/D-Sound2000/csw-even-trees/releases/latest)

Let $E_n$ be the rooted binary tree whose two branches at every fork differ in leaf count by at most one. **For every $1 ≤ k ≤ n$, the tree $E_n$ maximizes the number of leaf subsets inducing $E_k$ among all rooted full binary trees with $n$ leaves.** Children are unordered, each subset counts once, and several hosts may attain the maximum.

Czabarka, Székely and Wagner proved the asymptotic extremal result and posed the exact finite maximum as Conjecture 1 in *SIAM Journal on Discrete Mathematics* 31 (2017), 1732–1750. Brosch and Puges explicitly listed the finite question among the open problems in §6 of *Mathematical Programming* 218 (2026), 505–561. The manuscript proves the finite bound by a four-subtree comparison and induction. [Original paper](https://doi.org/10.1137/16M1060741) · [Subsequent discussion](https://doi.org/10.1007/s10107-025-02305-1) · [Manuscript PDF](manuscript/CSW_Lean_Verified.pdf) · [LaTeX](manuscript/CSW_Lean_Verified.tex)

## Verify the theorem yourself

From the repository root, with Python 3.11+ and elan available, run:

```sh
elan toolchain install leanprover/lean4:v4.19.0
build_dir="$(mktemp -d)/build"
python3 verify.py --lean "$(elan which lean)" --out "$build_dir" --jobs 4
python3 numerical/verify.py
python3 numerical/verify_independent.py
cat "$build_dir/logs/CSW.Theorem.log" "$build_dir/logs/CSW.MathlibInterface.log"
```

With Lean 4.19.0 already installed, supply its executable directly. The build checks the pinned upstream sources and compiles them in an empty directory. No AI service is required. The kernel checks 251 base comparisons and the induction that covers all larger sizes. An independently written Lean statement checks the quantifiers, and the Mathlib formulation identifies occurrences with actual finite sets of leaf subsets. The four exported theorems report exactly `propext`, `Classical.choice`, and `Quot.sound`. [Theorem](CSW/Theorem.lean) · [Definitions](CSW/Tree.lean) · [Subset semantics](CSW/Conformance.lean) · [Mathlib formulation](CSW/MathlibInterface.lean) · [Certificate](CSW/Certificate.lean) · [Independent statement](reproducibility/Statement.lean) · [Axiom auditor](reproducibility/CheckTrust.lean) · [Axiom output](AXIOMS.txt) · [Actions workflow](.github/workflows/verify.yml)

## Research direction and review

**Dhruv Soundarapandian** directed the project, co-designed its multi-agent pipeline, selected the conjecture, directed the investigation toward the four-subtree inequality and set the verification standard. Codex implemented the pipeline. AI research agents developed the argument and formalization agents wrote the Lean proof. Separately initialized AI reviewers reconstructed the conjecture from the source, challenged the argument and checked computational evidence. The reusable pipeline is included for researchers who want to inspect or adapt that process. [Pipeline](pipeline/README.md) · [Contributions](CONTRIBUTIONS.md) · [AI disclosure](AI_DISCLOSURE.md)

The unrestricted theorem has passed local clean-source verification. The workflow badge reports GitHub's own run status. The project's literature search located no earlier complete resolution. Publication priority remains open. Dhruv Soundarapandian personally reviewed the proof and agrees with its results. He is the named manuscript author. External professional review remains pending. The manuscript has not been submitted to arXiv or a journal. [Verification report](FORMAL_VERIFICATION.md)

The proof-source snapshot in this repository is commit `1cabc1193a21287f9fab2e309fcb0836722253e3`. Its Lean files match the private research freeze `281d993` byte for byte. [Research decisions](evidence/PROJECT_RECORD.md) · [Mathematical audit](evidence/MATHEMATICAL_AUDIT.md) · [Literature audit](evidence/NOVELTY_REPORT.md) · [Licensing](THIRD_PARTY.md)
