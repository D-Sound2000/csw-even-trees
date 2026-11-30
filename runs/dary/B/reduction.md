# B. Exact root criterion, all arities

Fix d ≥ 2. Write P_j=E_j^d and F_j(x)=c(P_j,E_x^d) for x>0; put F_j(0)=0 for j>0 and F_0(x)=1 including x=0 (an omitted branch). For j≥2 pad the multiset of positive leaf sizes of children of P_j by zeros to length d and call it M_j. For a host root with child subtrees T_1,…,T_m (2≤m≤d), pad with formal empty slots. For positive i let u_i(T)=c(P_i,T); u_0(T)=1; u_i(empty)=0 for i>0. Then

u_j(T)=Σ_l u_j(T_l)+Σ_{a distinct permutations of M_j} Π_l u_{a_l}(T_l).

Indeed, each successful subset is either internal to one branch, or meets at least two branches and induces the target root at the host root. For a crossing subset its occupied slots and the sizes of all restrictions determine exactly one permutation. Conversely an allowed permutation and an independent choice of one matching subset per occupied child determine a unique subset. For even targets, equal child sizes imply identical requested shapes, so no multiplicity correction beyond distinct arrangements is needed. Padding empty slots creates no extra choices. The one-leaf target instead has exactly as many copies as there are leaves.

For integer x_l≥0 with 2≤#{l:x_l>0}≤d, n=Σ_l x_l, let S_j(x) be the RHS above with counts F_i(x_l). The original conjecture is equivalent to S_j(x)≤F_j(n) for all these x and 2≤j≤n. Necessity uses the explicit join of even branches. For sufficiency use strong induction on host size simultaneously for every target. Every occupied child is strictly smaller than n. The recurrence is monotone in all nonnegative child counts. Larger-than-host targets contribute zero. Thus the child bounds and the partition inequality imply extremality at n. A negative partition inequality immediately yields an original counterexample; a negative intermediate exchange only refutes that exchange argument.

A related unconditional exact witness reduction: choose a smallest host size for which any target is counterexample; replacing all children by even trees preserves or increases the offending score. Distinct permutations permit computation by coefficient extraction with products of polynomials in up to two marker variables (one for each positive target child size).

Scope: rigorously derived structural equivalence, still requires proving the partition inequality or finding a violation. Dhruv proposed this reduction in the task; Worker B supplies its proof and boundary treatment.
