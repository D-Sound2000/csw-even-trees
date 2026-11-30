# Mathematical audit of the finite even-tree proof

**Verdict.** All three fresh, separately executed AI reviewers accepted the unrestricted argument. They independently read the original problem and sealed their interpretations before receiving the anonymous candidate. The coordinator withheld the other reports until their independent verdicts were complete. No counterexample or mathematical defect was found. No repair was required. The revised expert-review manuscript makes several dependencies explicit. A separate final transcription review compared its theorem, all 23 mathematical displays, finite pseudocode and table to the accepted proof and inspected all six rendered pages.

## Claim and meaning of verification

For every pair of integers $1\le k\le n$ and every rooted unordered full binary tree $T$ on $n$ leaves, $c(E_k,T)\le c(E_k,E_n)$. Here $E_n$ recursively splits into floor and ceiling halves. Occurrences count leaf subsets. Restriction contracts unary vertices and retains the least common ancestor of the selected leaves as root. Equality can hold for multiple hosts. The sign of the inequality, the finite quantifiers, and the recursive definition agree with the source. The argument does not classify the maximizers or extend to higher arity. [CSW, Conjecture 1, preprint p. 8](https://arxiv.org/pdf/1601.07149#page=8)

The six-page manuscript is the full argument. The only indispensable computation is a finite seed of 251 exact integer inequalities. The independently executed stress tests below provide evidence about the implementation and catch some natural false extensions. The infinite range is covered by the inductions.

## Logical dependencies

In this diagram $P(s)$ means extremality for target $s$ at **all** host sizes. Under a least failing target $k$, put $H=\lceil k/2\rceil<k$.

~~~mermaid
flowchart TD
    S["P(s) for s ≤ H"] --> D["Deletion and lifting bounds"]
    D --> G["Complementary growth and error bounds"]
    R["Root recurrence and nesting"] --> G
    R --> B["251 finite checks"]
    G --> Q["Base columns and high-host transfer"]
    B --> Q
    Q --> M["Positive adjacent minors"]
    R --> L["Pure crossing on the low strip"]
    L --> M
    M --> X["All ordered minors and four-subtree exchange"]
    S --> T["Host induction proves P(k)"]
    X --> T
~~~

The accompanying 19-node graph records edges at lemma resolution. A topological sort succeeds. A negative control adding a dependence on the final conclusion produces a cycle. This checks the encoded graph. The mathematical justification for each descent is the following.

1. The outer hypothesis supplies $P(s)$ for $s<k$ at every host size. It controls arbitrarily shaped deletion and doubled hosts, even when a doubled host is larger than the one under consideration.
2. The complementary growth bound uses a simultaneous induction on the lower host index for all needed target columns. Its predecessor is a strictly smaller host. No determinant order is needed.
3. Prove the quantitative gap on $n\ge\max(j+1,2j-2)$ first. The predecessor column $\lfloor j/2\rfloor$ is smaller, and its host is in the same region or a verified base. The predecessor's already positive gap orders the child ratios.
4. Then prove positivity on all supported rows by increasing column. In the remaining strip the child determinant's lower host is at least its column, including equality. Each reduced minor has a strictly smaller column.
5. At fixed $k$, host induction permits replacing the *within*-branch $k$-counts by balanced-host counts only in strictly smaller children. The cross terms use smaller targets. Reapply these facts after a single switch has centered the new root. No extremality for the parent is used on the right-hand side.

## Adversarial findings

| Step | Main challenge and disposition |
|---|---|
| Restriction and recurrence (1) | Crossing subsets have a unique pair of restrictions. Equal pattern children contribute one orientation. Unequal children contribute two. Dropping the second orientation gives two triples in $E_4$ instead of four. |
| Four grandchildren | When at most two are occupied, restriction is unchanged. The four triples group in two pairs with determinant-times-increment gains. The inequality on their column indices follows from adjacent root-target sizes. With four occupied, residues $0,1,3\bmod 4$ have unchanged valid assignments. At residue $2$ the difference is a product of two ordered minors. Reversing its sign fails on the split $2+4$ at $k=6$. Dropping one triple group fails at $k=4$. |
| Singleton split | For $k\ge4$, both target branches have size at least two. Every old successful subset avoids the singleton. Restricting the rotated tree away from that leaf recovers the old opposite branch. This handles the case with only three available subtrees. |
| Deletion average (2) | Each successful set survives deletion of exactly the leaves outside it. The tree after deletion can have arbitrary shape. The smaller-target hypothesis applies. The zero multiplier at the support edge needs no division. |
| Doubling and partial lifting (3) | Projection distinguishes different original subsets. Full doubling yields $2^s$ lifts. Leaving $2-e$ original leaves undoubled yields at least $2^{s-2+e}$. The constructed tree can be unbalanced. Doubling $E_3$ already gives a $2+4$ root instead of $3+3$. |
| Complementary increment (4) | Increasing an even host gives a mean for crossing terms. For an odd host, work backwards from the next even host and bound the within-copy fraction by $2^{1-s}$. The required upper bounds are $1/s$ for even $s$ and $1/(s+1)$ for odd $s\ge3$. The edge cases $s=1,2,3$ and zero-weight terms are covered. |
| Crossing growth (5) | For $R\le S$ the intermediate ratio is the arithmetic or harmonic mean, according to host parity. The two consecutive relative gaps are $(S-R)/(2S)$ and $(S-R)/(S+R)$ in the appropriate order. Both are at least $(1-R/S)/2$. |
| Restoring within-child copies (6) | The errors have signs. Apply the nonnegative caps to their positive parts **before** using the multiplier at most one and divisor at least one. The scaled caps $8j2^{-j}$ and $6j2^{-j}$ give a combined loss of at most $14j2^{-j}$. The statement holds on $j\ge8,\ n\ge2j-2$. |
| Uniform margin | Going back up the chain, successive indices at least double. At $r\ge8$, the successive $r2^{-r}$ terms have ratio at most $1/128$. Total loss is at most $56/127$. Every prefix retains at least $1/2-56/127=15/254$. This gives the order used in the next transfer without assuming its conclusion. |
| Near diagonal and zero support | At $n=j$ the unscaled determinant is one. At $n<j$ it is zero. In $j+1\le n<2j-2$ the four entries are all crossing-only, so the $3\times3$ parity table gives a child minor times a positive square. At $(j,n)=(8,14)$ the false one-row extension predicts 82,308 while the actual determinant is 81,624. The proof assigns that row to the transfer region. |
| Arbitrary minors | When the smaller host cannot realize the larger target, its count vanishes and the sign is immediate. Otherwise all relevant denominators are positive and telescoping products extend adjacent ratio monotonicity to arbitrary ordered rows and columns. |
| From finite to unrestricted | Column one is explicit. For $j=2,\ldots,7$, the analytic tail begins at $n=2j^2$. Check every integer $j\le n<2j^2$ using the determinant expression, including its well-defined diagonal. High-host and low-strip induction cover all larger columns. For small $H$, only the needed base columns are used. |

## Finite certificate

| Column $j$ | Number of comparisons | Minimizing lower host $n$ | Smallest normalized gap |
|---:|---:|---:|---:|
| 2 | 6 | 7 | $7/6$ |
| 3 | 15 | 4 | $2/3$ |
| 4 | 28 | 30 | $1718440/1573857$ |
| 5 | 45 | 48 | $13468194728/13000332383$ |
| 6 | 66 | 8 | $8/11$ |
| 7 | 91 | 8 | $2/3$ |

The total is 251 and the global minimum is $2/3$, above the required $1/2$. Reproduction uses integer cross multiplication and reduces fractions for display. The public package includes the recurrence implementation and another checker summing contributions by depth of the least common ancestor. The separate private reports preserve the original programs of all three auditors, including the referee's marginal counts from inserting one leaf.

## Additional tests and failed shortcuts

Reviewer B directly pruned 31,280 nonempty masks across all 94 unordered host shapes up to nine leaves. It found a genuine tie at $n=7,k=5$: two hosts attain 18. It tested 1,485 split/target pairs, 27,328 masks for non-singleton switches and 8,176 masks for singleton rotations, and checked 1,198 growth pairs. These ranges overlap and should not be added as a single number of independent observations. Reviewer A and reviewer C each independently tested 502 nonempty masks on balanced hosts up to eight leaves and obtained all 251 comparisons through their separate counting routes. False sign, missing orientation, omitted triple group, and false domain extensions all produced the intended discrepancies.

The coordinator's first attempt to run a new checker contained a top-level docstring that the restricted interpreter refused. The revised checker ran successfully after removal of that unsupported syntax. The private audit keeps the failed input and exit. This was an execution compatibility issue. It changed neither a finite comparison nor a mathematical hypothesis.

The fresh archive test also identified a replay metadata error. Reviewer C put its exact JSON in a sealed Markdown report. The generic replayer expected a JSON file. Both checkers and their original outputs were present. The additional referee replay checks the original sealed values and byte digests. The proof, manuscript and mathematical verdict retain their earlier hashes.

## Can the proof be shortened or formalized?

One independently rechecked variant reduces the seed from 251 comparisons through count-table row 98 to 113 through row 49 by using column-specific starting margins. Its counts are $5+23+21+27+37$. The public addendum specifies the cutoffs and tests and the private archive contains the second checker's separate code and critique. This version supplies the sign needed for the switch. The original uniform quantitative proof is easier to review and remains the manuscript version. Eliminating the finite base or proving a substantially simpler global analytic estimate remains open within this investigation.

The finite natural-number recurrence, the four-entry determinant identity and the geometric bound are suitable first proof-assistant targets. The substantial work would be formalizing restriction of unordered trees and the two separate inductions with their support conditions. No executable Lean/Coq/Isabelle toolchain was found on the audit path, and no formal proof was produced. The graph checker and exact integer computations are independently reproducible parts of a human-readable mathematical proof.

## Status

The frozen candidate, three source interpretations and reports, exact programs and outputs, transcription sign-off, and earlier versions reside in the private archive. At the time of this audit, human mathematical sign-off and external professional validation were open. The [project record](PROJECT_RECORD.md) documents the subsequent personal review by Dhruv Soundarapandian. External professional review remains pending. Confidence, novelty and authorship have separate reports.
