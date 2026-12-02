# Finite extremality of even d-ary trees

**Author: Dhruv Soundarapandian.** Research direction and pipeline co-design by Dhruv Soundarapandian. Mathematical derivations, certificate generation, Lean implementation, and internal mathematical reviews by the Codex research team, with individual contributions recorded in [ATTRIBUTION.md](ATTRIBUTION.md).

For every integer $d\ge 2$ and all $1\le k\le n$, among all rooted $n$-leaf trees with between two and $d$ children at each internal vertex, the even tree $E_n^d$ attains the maximum number of distinct $k$-leaf subsets inducing $E_k^d$. Other trees may tie. This is the finite extremality statement of Dossou-Olory and Wagner, Conjecture 1.1.

| Read or verify | Resource |
|---|---|
| Manuscript and proof | [PDF](manuscript/finite-extremality.pdf) · [editable TeX](manuscript/finite-extremality.tex) |
| Exposition | [PDF](manuscript/even-trees-explained.pdf) · [editable TeX](manuscript/even-trees-explained.tex) |
| Lean declarations | [Dary.lean](formal/Dary.lean) · [fixed theorem and axiom queries](formal/audit/Unrestricted.lean) |
| First clean checkout | [Exit-0 receipt](verification/first-clean/receipt.json) · [complete log](verification/first-clean/verification.log) · [final kernel audit](verification/first-clean/final-audit.log) |
| Second clean checkout | [Exit-0 receipt](verification/second-clean/receipt.json) · [final kernel audit](verification/second-clean/final-audit.log) · [joint verification summary](verification/second-clean/final-verification.json) |
| Hosted kernel verification | [GitHub Actions run on the frozen proof revision](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46579095689) · [hosted CI record](verification/second-clean/hosted-CI.md) |
| Compiled proof and supporting evidence | [Compiled modules and restore instructions](verification/first-clean/artifacts/README.md) · [Supporting evidence](verification/first-clean/artifacts/EVIDENCE.md) |
| Citation and contributions | [CITATION.cff](CITATION.cff) · [contribution ledger](ATTRIBUTION.md) |
| Binary case ($d=2$) | [Binary proof and verification instructions](BINARY.md) |

### Lean verification

Two independent clean checkouts passed the unrestricted Lean 4.19.0 build on frozen revision `c9d1bc8a6623fd62427d174da7f64527605b89ef`. Each verified all 1,900 project modules, accepted all 11 transitive axiom reports, and exited with status 0. The first local audit reached 247,262 constants from the count theorem and the second reached 247,251. Both found all nine required proof dependencies. The differing reachable names are confined to Mathlib and Batteries. Across 241,729 imported project theorem records the transitive axioms were `propext`, `Classical.choice`, and `Quot.sound`. The first checkout completed on November 30, 2026, after reusing 1,180 verified objects from that checkout and compiling its remaining 720 modules. The second checkout completed on December 1, 2026, using a separate project output and dependency cache. [First clean build](verification/first-clean/) · [Second clean build](verification/second-clean/)

GitHub Actions also passed the unrestricted kernel workflow on the frozen revision using Ubuntu and Lean 4.19.0. That run compiled all 1,900 project modules, accepted the 11 axiom checks, and found the nine required dependencies. [Hosted kernel job](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46579095689/job/142408850152) · [Reproduction instructions](formal/README.md)

Three independent AI reviewers reviewed the mathematical argument. No external human mathematical review is recorded. A prior public proof claim for the binary case appeared on November 19, 2026. The present formal theorem covers all arities. [Binary proof claim](https://github.com/mxym/math/pull/181)

### Research archive

- [Proof dossier (PDF)](manuscript/finite-extremality.pdf) and [frozen unrestricted argument](runs/dary/W3/unrestricted.md)
- [Review 1](runs/dary/reviews/U3one/verdict.md), [review 2](runs/dary/reviews/U3two/verdict.md), [review 3](runs/dary/reviews/U3three/verdict.md), and [full-target receipts](runs/dary/W3/recovery/)
- [Third-window strategic checkpoint](runs/dary/W3/checkpoint-30.md), [literature check](runs/dary/W3/priority.md), and [contributor record](ATTRIBUTION.md)
- Run `python3 verify_unrestricted.py` in a Git checkout to verify the frozen submission and three scoped receipts. Add `--full --independent` to reproduce the substantial exact certificate suites and separately implemented scans.
- [Lean verification evidence](formal/README.md)

- [120-minute checkpoint and verification status](runs/dary/checkpoint-120.md)
- [Frozen ternary proof](runs/dary/ternary/proof.md) and [terminal comparison](runs/dary/S2/terminal-compact.md)
- [Frozen large-arity proof](runs/dary/S2/cofinite-arities.md) and [independent mathematical audit](runs/dary/reviews/L2/verdict.md)
- [Published source](sources/paper.pdf), [target interpretation](runs/dary/target.md), and [attribution](ATTRIBUTION.md)

Run the quick standalone small-width check with `python3 runs/dary/baseblock/direct_replay.py`. To replay the compressed infinite reduction's terminal inputs, rational tail bounds and separate tower certificates, use `python3 runs/dary/recovery/replay-final.py`. The original scoped candidate submissions are preserved verbatim; their accompanying reviews record acceptance or objections.

# Mathematical research pipeline

A Codex session coordinates real agents. Python stores the durable investigation record and runs bounded, exact experiments. Each investigation has a single approved mathematical target. A witness, independent checker and cited argument can travel independently of Codex.

## Start here

Open this repository as the working directory in a Codex session with subagent support. Say:

> Use AGENTS.md to prepare a target brief for [paper, page, conjecture]. Show me the exact statement, relevant prior work, and a recommended first reduction. Wait for my approval of the target and interpretation before starting the investigation.

For resumption, supply the existing run directory and ask the coordinator to resume under its recorded budget. For the reference demonstration, see demo/euler/REPORT.md. Run the software and math regression suite from the repository root:

```sh
python3 -m unittest discover -s tests -v
python3 demo/euler/replay.py
```

Use Python 3.10+ on a POSIX host supporting flock. The release records tested interpreter versions in the demonstration. There are no package installations or API keys. Git versions the code, role instructions and durable evidence.

## Roles and state

The coordinator owns the single run ledger. It can perform literature review itself, delegate distinct research branches, and commission a fresh verifier. Publication is an on-demand role. Role instructions live in roles/ and reusable mathematical procedures in .agents/skills/. DECISIONS.md explains the agreed operating policy. RESOURCES.md records evaluated tools and when a new dependency would help.

Create a directory per run. Use ledger.py RUN COMMAND --help for argument details. A minimal sequence appears below; each referenced evidence file must already exist below the run directory. TARGET and SOURCE identify the actual published statement. approval.txt must quote or reference the user's actual decision, including its scope.

```sh
python3 ledger.py runs/example init "TARGET" "SOURCE"
python3 ledger.py runs/example approve-target interpretation.md approval.txt
python3 ledger.py runs/example guard
python3 ledger.py runs/example delegate structure orders/structure.md
python3 execute.py runs/example/experiment.py --run-dir runs/example --seconds 15 < runs/example/input.json
python3 ledger.py runs/example retire structure "Recorded reduction and exact output"
python3 ledger.py runs/example freeze verifier-a independent-formalization.md
python3 ledger.py runs/example present verifier-a witness.json
python3 ledger.py runs/example verify verifier-a verification-manifest.json
python3 ledger.py runs/example status
```

Archive experiment stdout and stderr separately. Use note to record actual instructions, follow-ups, failed branches, output paths, sources, decisions and personal contributions. Commit source, exact inputs/outputs, checker and supporting proofs at each milestone. A verification manifest supplies argument, assumptions, adversarial review and, for computational results, a checker and reproduced output. Exhaustive proofs additionally require a coverage argument. The live demo contains actual examples. The ledger snapshots evidence files by SHA-256 and enforces ordering. The verifier is responsible for mathematical sufficiency. The coordinator is responsible for authentic attribution and approval evidence.

### Budget and stopping rules

One shared clock measures active investigation time across all workers. The first limit is 30 minutes. A recorded report and explicit continuation approval release the balance of the initial 120 minutes. Going beyond that total requires a new report and a specific approved extension. Pause excludes waiting time but preserves elapsed time. A crash during an active window conservatively charges elapsed time through the next stop. Before a session handoff, quiesce all researchers, save status, then pause. Each new run needs its own target approval.

Use guard before each dispatch and execute.py --run-dir for experiment deadlines. The coordinator monitors live subagents and interrupts them before a checkpoint. The host owns their lifecycle; this Python program cannot asynchronously revoke a Codex tool call. Keep a collection margin and avoid dispatching operations that could outlive the window. Ledger mutations that conduct research are refused after expiry. Subsequent accounting and progress reports remain possible.

### What is an outcome?

A branch may fail while its parent investigation succeeds. Record each branch separately. Use **verified** for a specific accepted result, **partial** for an evidence-backed lemma, reduction or scoped computation, **failed** for an attempted route with a diagnosed failure, and **inconclusive** for a target left unsettled at termination. Record finite coverage precisely. Track novelty, human review and external validation independently. If contradictory evidence arises, reopen the affected conclusion before using it in a paper.

A publishable packet includes source and interpretation, independent verdict, full evidence, renewed literature review, reproducible commit and human approval after understanding the result. External publication always needs separate permission.

## Replaying a computational verdict

Run `python3 replay_verdict.py RUN_DIR VERIFIER_ID` to execute the sealed checker against its archived input and compare its exact JSON output. The default input is the presented candidate packet. If the checker needs a separate JSON input, include its run-relative path as the manifest's `input` field. Computational scripts for this backend expose `solve(data)`. To replay a completed benchmark omit `--run-dir` in standalone execute.py commands; that option is for active research and correctly refuses new work on finished runs. Keep live-run output redirection out of offline snapshots.

Use `ledger.py RUN record ACTOR FILE.json` for structured attempts, delegation, decisions and contributions. Each record carries kind, branch, observation, action, status and an artifacts array of run-relative paths. The ledger snapshots attached contents. Mark retrospective records explicitly. A branch observation cannot grant internal verification.

The experiment runner evaluates a restricted Python syntax in a time-limited child. Its capabilities include exact integers, bounded lists and mappings, local functions, loops and simple comprehensions. It rejects imports, host I/O, native code, floating-point operations and unsupported syntax. Per-job budgets include elapsed time, interpreted operations, integer size, input/output size and container sizes. The CLI help gives the time and step options. This is a small-experiment backend. General scientific Python, distributed searches and large graph packages require a separately validated execution environment. Shared Codex contexts and discretionary shell access are outside the runner's security boundary.
