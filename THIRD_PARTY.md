# Licensing and third-party material

The MIT license in LICENSE covers the project's original Lean source, software, workflows, pipeline role instructions and skills, and accompanying technical documentation. The project contributors offer their own licensable rights. The credit record identifies the research director and the AI systems used to produce particular contributions.

The original manuscript text, equations as typeset and project-authored figures in manuscript/CSW_Lean_Verified.tex and its PDF are offered under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/legalcode). Credit the project by title, link the license, and indicate any changes. The repository citation identifies the research artifact. The manuscript byline awaits human approval.

## Vendored inputs

The offline dependency archive contains 558 Lean modules from the eight packages below. The exact commits and source-tree hashes are in [vendor-lock.json](reproducibility/vendor-lock.json). Each package's own Apache License 2.0 text is inside the archive under licenses/ using its package key. Source copyright notices are preserved. Each pinned upstream root was inspected for a separate NOTICE file. None contained one.

| Package key | Upstream |
| --- | --- |
| LeanSearchClient | [leanprover-community/LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/25078369972d295301f5a1e53c3e5850cf6d9d4c) |
| Qq | [leanprover-community/quote4](https://github.com/leanprover-community/quote4/tree/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02) |
| aesop | [leanprover-community/aesop](https://github.com/leanprover-community/aesop/tree/5d50b08dedd7d69b3d9b3176e0d58a23af228884) |
| batteries | [leanprover-community/batteries](https://github.com/leanprover-community/batteries/tree/f5d04a9c4973d401c8c92500711518f7c656f034) |
| importGraph | [leanprover-community/import-graph](https://github.com/leanprover-community/import-graph/tree/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b) |
| mathlib | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) |
| plausible | [leanprover-community/plausible](https://github.com/leanprover-community/plausible/tree/77e08eddc486491d7b9e470926b3dbe50319451a) |
| proofwidgets | [leanprover-community/ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4/tree/c4919189477c3221e6a204008998b0d724f49904) |

The three ProofWidgets JavaScript files are project-generated build outputs of the pinned upstream TypeScript. Their sources and separate SHA-256 hashes accompany them. They retain the upstream ProofWidgets license. React and the Lean infoview are external imports in these widget outputs. The Lean compiler and its standard library are installed independently under the terms of the [Lean release](https://github.com/leanprover/lean4/tree/v4.19.0). The Lake manifest also pins Cli, whose source is outside the required offline import closure.

The manuscript PDF embeds subsets of Latin Modern, Computer Modern and AMS math fonts. Font designs and programs retain their respective upstream terms. [Latin Modern](https://ctan.org/pkg/lm) · [AMS fonts](https://ctan.org/pkg/amsfonts)

Bibliographic entries and links identify prior scholarship. Published third-party articles are available from their cited publishers and repositories.
