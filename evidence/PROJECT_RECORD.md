# Project decisions and their provenance

Dhruv Soundarapandian co-designed and directed the research. Codex implemented the pipeline and its proof-checking software. The separately executed research and formalization agents developed the mathematical argument and Lean proof. Separate AI reviewers assessed these artifacts. The following dated sequence identifies the supporting records in the retained research history. The private Git object IDs are provenance identifiers. The public repository begins with a distinct history.

| Stage | Documented decision or event | Earlier research revision and evidence |
| --- | --- | --- |
| Research design | Dhruv approved the role architecture, up to three independent approaches, a source-first verifier, exact computation, staged time budgets and human approval gates. | `0d050fd`, [design record](../pipeline/DECISIONS.md) |
| Acceptance | Dhruv required an acceptance test before investigating an open problem. The positive witness and the misleading exact equality were evaluated by separate verifier runs. | `60c7a2c`, [replayable fixture](../pipeline/demo/euler/REPORT.md) |
| Target selection | Dhruv selected the finite balanced binary-tree conjecture and authorized the first research window. | `de788ab`, original target approval |
| Strategy | After the first checkpoint, Dhruv directed the team to “Prioritize the remaining four-subtree inequality for arbitrary pattern sizes.” The AI team supplied the mathematical deductions. | `60923b8`, second-window approval |
| Adversarial audit | Separate AI reviewers independently interpreted the problem and examined the proof. Dhruv approved that audit and required formal verification of the unrestricted theorem with independent semantic checks. | `23ea589`, [mathematical audit](MATHEMATICAL_AUDIT.md), and `f2f44f0`, formalization authorization |
| Proof and delivery | Agents produced the Lean proof, independent conformance checks and clean builds. | `281d993`, frozen production modules; `1c9df9a`, completed delivery |
| Personal proof review (November 30, 2026) | Dhruv Soundarapandian confirmed, “I have formally reviewed the proof myself and I agree with its results.” | Direct statement by the project director accompanying this attribution revision. |

The proof is locally kernel-checked. The historical [literature search](NOVELTY_REPORT.md) found no earlier complete resolution within its stated coverage. Dhruv is the named manuscript author. Publication priority and external professional review remain open.
