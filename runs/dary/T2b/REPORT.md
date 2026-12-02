# T2b research handoff — five occupied grandchildren

**Status.** Four mathematical subcases derived; fresh independent verification pending. The target under study is ternary k=3p+b, p≥3, b=0,1,2. A ternary root partition v=(s,m,x) is sorted by size. Each even child is split into three grandchild capacities, with consecutive cyclic scattering of its high entries, and the capacity array is transposed. In the five-occupied-cell contribution exactly one target child splits into three light cells and each other target child occupies one heavy cell. Each result below says this contribution cannot decrease upon transposition. None constitutes the whole mixed-root comparison. The roles of s,m,x are parent capacities; t and u denote grandchild capacities.

| File | Mathematical scope | Main ingredient |
|---|---|---|
| smallest.md | Every s≤3p−3, all m,x and all b | The first row supports no whole heavy width; each new split column dominates that row. The off-diagonal heavy products improve by row majorization. Only support and monotonicity are needed. |
| constant-rows.md | All s,m,x divisible by three | F_P(t)/sqrt(ΠF_l(t)) increases for both heavy widths, by cloning and deletion. AM–GM and negative association of three distinct indices complete the comparison. |
| two-levels.md | All nine capacities in {t,t+1}, arbitrary high-cell pattern from the scatter | The light score of a split is a cubic in its high-count r; all three possible balancing moves compare with a linear heavy row sum, including the zero-heavy boundary. |
| two-equal-minima.md | Root (3t,3t,x), every x≥3t, for every p≥18 and some smaller p | Growth of a heavy profile dominates the 3/2 power of each light profile; the high row's light pair and triple increments are paid by mixed and two-heavy gains. |

All four comparisons apply for every choice of the splitting child width, so summing is valid. The last three statements assume finite extremality of the smaller targets at all host sizes in order to use clone/deletion inequalities. The unbounded domains of the mathematical results are handled in the arguments; computations only give corroborating examples and obstructions to alternative proofs. T2b derived these statements after finishing the independent T2 review. The original conjecture and root decomposition are due to Dossou-Olory and Wagner; the scatter construction came from branch A. Branch S2 established three-cell polarization and independently developed the row-majorization observation. This note records no claim of novelty or external review.

## Exact diagnostics

All mathematical programs were invoked only through execute.py with --run-dir runs/dary, 30 seconds and 2,000,000 interpreter steps. The 42 first actual-v1 invocations hit the guarded interpreter's restriction on subscript augmented assignment and returned no verdict. The corrected actual-v2.py covers 588 exact root partitions in actual-v2-jobs.json and 2,415 additional partitions in actual-more-v2-jobs.json. All 111 invocations exited 0. The 3,003 comparisons range across the listed p between 3 and 244; no decline occurred in the total five-cell count or either separate split-width count. These are selected tests, not an exhaustive range of host sizes.

The other programs test deliberately enlarged profile models. Coefficientwise threshold polarization fails in skips-threshold-v2.py, and assuming ordered successive light growth in skips-tp-v1.py does not repair coefficientwise positivity. For a concrete signed coefficient see outputs/coeff-v2-1.out (old 576, new 0). For an actual objective decline in an artificial proxy with ordered positive light profiles and bounded within-row ratios, see outputs/proxy-v4-86.out together with proxy-v4.py. There the heavy residual thresholds are allowed to activate independently three ranks apart. These are obstructions to proof relaxations and do not contradict the source conjecture. The unsuccessful first threshold-matrix invocation and three step-limit diagnostics in the ordered-threshold tests remain archived. No unresolved attempt is counted as either a passing or failing mathematical comparison.

The exact code paths are runs/dary/T2b/actual-v1.py, actual-v2.py, skips-v1.py, skips-threshold-v1.py, skips-threshold-v2.py, skips-tp-v1.py, proxy-v1.py through proxy-v4.py, bern-v1.py and launch.py (all basenames relative to this directory). The first four actual/threshold source versions and raw diagnostics are retained. Each group has JSON inputs, stdout, stderr and numeric status in outputs/. For a nonmutating manual replay from the repository root, run for example

    python3 execute.py runs/dary/T2b/actual-v2.py --run-dir runs/dary --seconds 30 --steps 2000000 < runs/dary/T2b/outputs/actual-more-v2-68.json

The sealed index manifest.sha256 records every candidate, program, job list, output and this report, with paths relative to T2b. The exact evidence archive T2b-evidence.tar.gz contains all indexed items and the index. The previously completed referee verdict and its independent evidence are in reviews/T2, outside this research handoff.

## Remaining issue

The five-cell comparison with three or more capacity levels, heavy support on every row, and staggered, unequal rows remains open outside the specific cases above. Other occupancy buckets must also be addressed to derive a full scatter theorem, and that theorem itself requires a valid passage back to the finite root maximum. No unrestricted-target result was established here.
