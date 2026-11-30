# Branch C handoff, 2026-11-30

The source is Dossou-Olory and Wagner, *Further results on the inducibility of d-ary trees*, Australasian Journal of Combinatorics 81 (2021), pp. 1–24, Conjecture 1.1 and Lemma 2.1. The finite count conjecture is the universal inequality in the number of induced copies. Failure would consist of a permitted pair of sizes and an admissible rooted host with strictly more copies than its even counterpart. For n<k, counts both vanish.

## Results

- **All stars.** For every d≥2 and every 1≤k≤d, every n≥k and every admissible n-leaf host, the even n-leaf host attains the maximum. See [star-proof.md](star-proof.md). Targets with k≤2 count every leaf subset.
- **One- or two-leaf branches.** For d≥3 and d<k≤2d the same conclusion holds. See [one-or-two-proof.md](one-or-two-proof.md). Together with the preceding theorem this covers every k≤2d for all d≥3. The case d=2,k=3 also holds trivially since there is one binary tree on three leaves.
- **Alternate three-leaf proof.** [star3-proof.md](star3-proof.md) proves k=3 for all d by explicitly estimating a cubic function, then distinguishing improving transfers from a dominant root branch.
- Both proofs retain every permitted internal arity by padding with zero-size branches. They are partial results and have not been independently peer reviewed or formalized here. No complete resolution or general counterexample is claimed.
- All proofs in this directory were derived by worker C during this task from the supplied source. The original conjecture is due to the source authors. Investigation scope and attribution requirements came from Dhruv Soundarapandian. The initial one-deletion line was independently identified by multiple workers and redirected by the coordinator before a C proof was written. No literature-priority claim has been made.

## Exact computational controls

All research scripts use the approved bounded interpreter with --run-dir runs/dary, absolute deadline 1796055970, maximum 30 seconds, and at most 2,000,000 interpreter steps per invocation.

- check-star3.py independently generates every unordered host shape recursively through n=7, and counts stars from the three pairwise common-prefix depths of leaf paths. At d=3,4 the even host attained all tested maxima across 2,598 and 3,532 triples, respectively. Inputs and outputs are the check-star3-input and check-star3-output files.
- check-small-targets.py recursively enumerates shapes using nondecreasing child IDs. Every shape has a unique multiset of canonical child IDs, so this includes each isomorphism class exactly once. Restricting literal masks prunes unselected branches and suppresses unary vertices, recursively returning the canonical tuple. Through seven leaves it evaluated 1,365, 429, 3,310, and 1,871 subsets for (d,k)=(3,5),(3,6),(4,4),(4,5), respectively. Every measured maximum matched the even-host count. See check-small-output files.
- check-increments-v2.py calculated the balanced-host count from the root recurrence and independently cross-checked first and second differences, upper envelopes, monotonicity and superadditivity. It covered d=3,4,6,8 with n=0..60,50,30,18 respectively and every k=3..2d. All 1,126 first-difference checks, 1,126 second-difference/envelope checks and 11,860 additivity checks passed. See check-increments-v2-output files. The first attempt used the unsupported int() builtin; the original script and error logs are preserved and yielded no verdict.

## Limitation and continuation

For targets with more than two leaves in a root branch, the crossing polynomial can depend on the host branch shapes. Simultaneous induction still majorizes the root score by balanced branches if all smaller-size cases hold. What is missing is a suitable lower estimate for the score change under transferring one unit between root branches. The explicit quadratic difference kernel for the one- or two-leaf branch result depends on the special polynomial L(a)=a+binom(a,2)z.
