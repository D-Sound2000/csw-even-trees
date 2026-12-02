# Running the next investigation

## Prepare the working directory

With the CSW repository available locally, unpack the starter ZIP. From that unpacked directory run the following, substituting your checkout and a new destination. The reconstruction reads the Git objects at public revision 8734ea5. It works offline if that revision exists locally. The destination will contain the original pipeline, roles, skills, acceptance fixture and MIT license, plus the additions described below. Python 3.10+, Git and a POSIX host are required. Lean is optional until a formalization is commissioned.

```sh
python3 reconstruct.py /path/to/csw-even-trees /path/to/new-investigation
cd /path/to/new-investigation
python3 -m unittest discover -s tests -v
python3 demo/euler/replay.py
python3 tree_benchmark.py
```

Open the new directory as the workspace in a session capable of independent workers, initialize Git there for a live investigation, and use the prompt below. The Python utilities run offline. The session launches research workers and retrieves literature. A fresh context in a shared working directory gives procedural separation. A source-only workspace with separate read permissions gives stronger separation when the host supports it.

## First message for a new target

> Prepare a brief for [paper, version, page and conjecture, or an explicitly labeled proposed extension]. Give the exact quantifiers, object equivalence, counting convention, boundary cases, known results and what a decisive answer would look like. Identify one literal small-instance checker, one structural reduction that could change the problem, and the smallest example that would distinguish it from a tempting false rule. For a proposed extension check the relevant literature before making a novelty claim. Show the scope and the first decision the experiment will inform. Follow the project's existing target approval and budget procedure.
>
> Once authorized, give genuinely different jobs to the smallest number of workers needed. Start the direct checker from the source definitions. Give the structural worker the freedom to reject the computational framing. Compare them on an exact common domain, retain disagreements, and record which assumptions make any reduction exhaustive. At the checkpoint give the strongest verified result, the first unmet proof obligation, a test or lemma that would resolve it, and what you will stop doing if it fails. If there is no discriminating next step, close with the partial result.
>
> On a proposed solution, freeze an independent reader's interpretation before giving them the candidate. Ask them to identify whether it settles the complete approved claim, test a deliberate near miss, and seal their exact checker input and output where applicable. Use the full-target receipt below before reporting the conjecture resolved. Treat novelty, human review and external review as separate facts.

## Three roles for the first window

| Role | First artifact | Stop or redirect when |
|---|---|---|
| Literal definitions and independent enumeration | Exact small truth table plus one worked positive and negative example | The reduced program agrees across the declared domain and the intended boundary controls pass |
| Structural reduction | A lemma with all hypotheses, or a small example falsifying it | The lemma either reduces the unbounded obligation or a counterexample shows which hypothesis fails |
| Search for exceptions, when justified | A witness in the original objects or a precise coverage statement with its checker | Larger inputs would test the same claim without resolving the current uncertainty |

A verifier comes later in a fresh context. The mathematical roles can change when evidence changes. For an explicit counterexample, stop discovery once the object and independent checker settle the statement. For a universal theorem, specify how each case reaches a smaller case and how the finite computations cover all base obligations.

## Full-target receipt for new runs

The frozen upstream ledger permits reviews of partial results. For the decisive review, the verifier should add two fields to their normal verification manifest, after checking the complete proof or the actual counterexample against the approved interpretation.

| Field | Value |
|---|---|
| `resolves_interpretation_sha256` | Digest from the run ledger's `interpretation.sha256` |
| `resolving_candidate_sha256` | Digest from `verifiers[VERIFIER].candidate.sha256` |

Leave these fields absent on partial results. Include the complete argument or an immutable reference to its version inside the candidate packet. The two fields record the verifier's mathematical judgment. Software can check artifact identity and consistency. It cannot judge semantic implication. For computational reviews, put the exact expected JSON in its own file and name it under `reproduction`; explanations belong in the argument.

After `ledger.py RUN verify VERIFIER MANIFEST` succeeds, run:

```sh
python3 check_resolution.py RUN VERIFIER > RUN/resolution-receipt.json
```

Check its exit status before relying on the receipt. It checks the sealed evidence hashes, the two scope bindings and every review presented with the identical candidate bytes. It reruns the selected computational checker. An adverse or unfinished review of those bytes prevents a receipt. Differently encoded competing claims still need mathematical reconciliation. If the receipt passes and outstanding objections are resolved, finish through the existing ledger and commit the receipt. This is an additional pre-close command. The original `ledger.py finish` remains backward-compatible and can be invoked independently.

## First adjacent pilot

For n ≥ 6, classify the unordered root splits a + b = n for which some host with that split maximizes the number of induced copies of the balanced tree on n − 2 leaves. The deliverable would be an exact eligibility criterion for all n, with proof. The prior two-deletion argument and the family n = 4m + 2, k = 4m are inputs. Reproducing either alone is insufficient. The first stage is to check for an existing classification, including the private two-deletion proof; this brief makes no claim to publication priority.

For a fixed split, the established CSW theorem and the nonnegative root recurrence show that choosing balanced children gives the maximum attainable at that split. Thus root-split equality can be decided from counts on balanced trees. Classifying *individual maximizing host shapes* would require tracing equality within the children too. Keep that larger question separate. Start with the diagnostic `tree_benchmark.py`. It compares direct leaf-mask pruning over every unordered shape through ten leaves with a second calculation that uses sizes alone. The archived tie at (10,8) and the false one-step rule at (7,6) give positive and negative controls. This regression is trusted fixed code, separate from the guarded interpreter for newly generated experiments.

## Measuring whether an optimization helped

For research efficiency, compare a single fresh worker and the proposed workflow on the same unseen target packets with the same model and comparable total resource allowances. Give each side the same benchmark facts, separate workspaces and a blind referee. A known result may already be in the model's training data; include held-back variants or previously generated controls. Record elapsed time, worker count, metered compute or tokens when available, wrong full-target claims, successful replays and strongest independently justified outcome. An earlier checkpoint or lower worker cost for the same verified advance is a measurable improvement. One CSW reconstruction establishes functionality. It gives no discovery-rate estimate.
