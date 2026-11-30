# Five occupied grandchildren at ternary rows of constant capacity

Fix k=3p+b with p≥3 and b=0,1,2. Assume the finite extremality statements for the smaller target widths used below, at all host sizes. For a root with passing branch capacities 3t_1,3t_2,3t_3 and even branches, the operation transposing its 3×3 array of grandchildren cannot decrease the number of target copies with exactly five occupied grandchild cells. The assertion allows repeated capacities and p divisible by three. This lemma addresses one occupation count and the divisible-capacity case.

Fix a splitting child width h∈{p,p+1} from the target and let P,Q∈{p,p+1} be the other two widths. We may label these two and divide by two after summing assignments, even if their widths coincide. Let l_1,l_2,l_3 be the even ternary branch widths of h. Write c_i(t)=F_{l_i}(t), C(t)=∏ c_i(t), H(t)=F_P(t), J(t)=F_Q(t), with F recording even-on-even counts. There are three light cells in one row and a single heavy cell in each other row. With h≥3 there are no binary splits, so this describes exactly the five-cell bucket. Light assignments are averaged over all six permutations and a common multiplicity for distinct types cancels.

## Relative growth of the heavy count

On C(t)>0, both H(t)/sqrt(C(t)) and J(t)/sqrt(C(t)) are nondecreasing. A heavy count below its support is zero. On its support t≥P≥p, cloning and averaging gives H(t+1)/H(t)≥1+p/t. Deleting a leaf in an extremal even host and averaging gives c_i(t+1)/c_i(t)≤(t+1)/(t+1−l_i). Thus it suffices to prove

    (1+p/t)^2 >= product_i (t+1)/(t+1-l_i).

Set a=p/t∈(0,1] and d_i=(l_i−1)/p. The function G(a)=(1+a)^(2/3) [∏(1−d_i a)]^(1/3) is concave. Indeed each factor g_i=(1+a)^(2/3)(1−d_i a) is nonnegative and concave: the increasing concave power has nonpositive second derivative and the affine factor is decreasing. The geometric mean of three nonnegative arguments is concave and coordinatewise nondecreasing, so G inherits concavity. Here G(0)=1 and G(1)≥1+1/p. For the latter endpoint we require 4∏(p+1−l_i)≥(p+1)^3. The worst case has h=p+1, since the three sorted even branches increase coordinatewise with h. For p+1=3q+r the difference of the two sides is 5q³ when r=0, (q+1)(5q²−1) when r=1 and 5q³+10q²+4q when r=2. These are nonnegative since p≥3. Concavity gives G(a)≥1+a/p and cubing and rearranging proves the comparison. The same proof applies to J.

## The orientation comparison

If C(t_i)=0 at a row i, then F_P(t_i)=F_Q(t_i)=0 too. Any row assignment uses this row in one of its three roles and contributes zero before transposing, so nonnegativity settles this case. Indeed F_m(t)>0 for t≥m: one can restrict E_t to E_m by successively deleting from a larger branch and applying the same construction there. Otherwise let c=(C(t_1)C(t_2)C(t_3))^(1/3), z_i=sqrt(C(t_i)/c), u_i=H(t_i)/z_i and v_i=J(t_i)/z_i. Sort rows by t_i. All of z,u,v are nonnegative and nondecreasing, and ∏z_i=1.

The light assignment at a split row i has weight C(t_i), while each of the other two rows has three cell choices. Before transposing the relevant weighted sum is 9∑_{i,j,l distinct} C(t_i)H(t_j)J(t_l). After transposing there are three split-column choices. By AM–GM over the six light permutations their mean weight across the three rows is at least c. The heavy sums within either of the remaining columns equal ΣH and ΣJ. Including the same labels/permutation convention as before, the new total is at least 6c (ΣH)(ΣJ). The desired comparison therefore reduces to

    (Σ z_i u_i)(Σ z_i v_i) >= (3/2) ∑_{i,j,l distinct} z_i u_j v_l.

For clarity, if i,j,l are drawn uniformly without replacement, E[z_i u_j v_l]≤(Σz/3)(Σu/3)(Σv/3). Conditional on i, E[u_j v_l | i] decreases with the excluded index i: the two remaining ordered choices decrease coordinatewise as larger indices are excluded. Reverse Chebyshev thus bounds E[z_i u_j v_l] by E[z_i] E[u_j v_l]. Conditional on j, E[v_l | j] is decreasing, so the same argument bounds E[u_j v_l] by E[u_j] E[v_l]. Ordinary Chebyshev gives Σzu≥(Σz)(Σu)/3 and analogously for v. The displayed bound follows since Σz≥3 by AM–GM. Sum over the possible widths of the split child to finish.

Provenance: derived by research branch T2b, after independently completing the third-block verification. No outside source or worker computation was used to establish this lemma. The star recursion and target model come from the primary article. Cases with nonconstant rows remain outside this lemma.
