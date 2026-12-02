# Convexity of even-host counts, uniformly in arity

Worker A (Codex), derived during the first research window in response to the root-partition investigation directed by Dhruv Soundarapandian. The user supplied the padded partition reduction. The following consequence and the finite-difference proof are Worker A's deductions. This is a partial lemma.

Fix d≥2. Put F_s(n)=c(E_s^d,E_n^d) for n,s≥1. Set F_0(n)=1 for n≥0 as the weight of the unused slot and F_s(0)=0 for s≥1. For every integer s≥1 the sequence F_s(0),F_s(1),… is convex. Equivalently its first differences are nondecreasing.

First, every sequence is nondecreasing: E_x embeds as a restriction of E_(x+1), deleting a leaf from a branch of maximal size, recursively. If x+1≤d this deletes one leaf from a star. For x+1=d+1 delete one member of its unique cherry. A singleton is the terminal case. Selected subsets of the embedded E_x retain their induced shapes in E_(x+1).

For a target k≥2, write k=dq+b, 0≤b<d. In formal variable z set P_x=F_q(x)+z F_(q+1)(x). If b=0 only the constant coefficient is used. With n=dm+r, 0≤r<d, decomposition of root-crossing selections gives

F_k(n)=(d−r)F_k(m)+rF_k(m+1)+[z^b]P_m^(d−r) P_(m+1)^r.

For q=0 the constant term of each factor is 1 and k=b occupied singleton branches are required. For q≥1 all d positions are occupied, each with q or q+1 leaves. Each selection determines its actual occupied positions. No factorial is present. The formula also holds for empty and singleton hosts with k≥2 since their crossing counts vanish and the conventions above apply.

For n≥1 write S_k(n)=F_k(n+1)−2F_k(n)+F_k(n−1). We prove S_k(n)≥0 for every k simultaneously by strong induction on n. For k=0 or k=1 all second differences vanish. At n=1 and k≥2 the second difference is F_k(2)≥0.

If 1≤r≤d−1, subtraction of three consecutive rows cancels the linear within-branch term and gives

S_k(n)=[z^b]P_m^(d−r−1) P_(m+1)^(r−1) (P_(m+1)−P_m)^2.

The identity still holds when r=d−1 by evaluating the following row with r=d, which gives the same value as the next block's r=0. All coefficients are nonnegative by nesting.

If n=dm, m≥1, the differences on either side use the same unchanged d−1 factors P_m. Thus

S_k(n)=S_k(m)+[z^b]P_m^(d−1) (P_(m+1)−2P_m+P_(m−1)).

The linear part S_k(m) is nonnegative, and the final parenthesis has coefficients S_q(m), S_(q+1)(m), both nonnegative by induction at m<n. This finishes the proof without a hypothesis of finite extremality.

For k≥1, F_k(a+b)−F_k(a) is the sum of b first differences, each at least the corresponding first difference starting from zero. Since F_k(0)=0, F_k(a+b)≥F_k(a)+F_k(b). Consequently any root of degree less than min(k,d), k≥2, has no crossing copies and its even-child score is at most F_k(n). Under host induction all internal contributions in an arbitrary host obey that bound. Every minimal genuine counterexample must have root degree at least min(k,d). In particular, k≥d forces root degree exactly d. Its descendants may still have all permitted degrees.

## Stronger increment form for k≥d, d≥3

This deduction extends Worker C's sibling-alignment argument in C/one-or-two-proof.md to general targets using Worker A's convexity result above. Let u_k(x)=F_k(x+1)−F_k(x), let A(x) be the multiset of d−1 unchanged branch sizes upon incrementing x, and m=floor(x/d). If x=dm+r, A(x) has r entries m+1 and d−1−r entries m. Then

u_k(x)=u_k(m)+[z^b](P_(m+1)−P_m) ∏_{a∈A(x)} P_a.

All coefficients of P are superadditive in x because q=floor(k/d)≥1 and F_q and F_(q+1) are superadditive. All coefficients of ΔP are nondecreasing by convexity. For positive x,y prove u_k(x+y)≥u_k(x)+u_k(y) by induction on x+y, with the zero cases following from u_k(0)=0. The first terms at the smaller quotients satisfy the result by induction; use monotonicity to allow a carry in the total quotient.

For the product term, align sibling vectors A(x) and A(y). If their residues sum to at most d−1, use disjoint positions for their increments, so A(x+y) is the coordinatewise sum. Then each summed factor dominates the sum of the two individual factors. If the residues sum to at least d, choose increment positions whose union is all d−1 coordinates. At an overlap index i, reduce the summed size there by 1. The new vector has exactly (r_x+r_y−d) increments above its new floor and hence is A(x+y). At the reduced index both original sizes are ≥1, so the new size dominates both originals separately. Other indices keep their summed sizes. There is at least one such other index. The product of the remaining new factors therefore dominates the sum of both original products, by expansion with nonnegative coefficients. Multiplying by the factor at i bounds the sum of the two full original products. Finally ΔP at the new quotient dominates both original multipliers. Coefficient extraction gives the asserted superadditivity. Telescoping u_k(x+j)−u_k(j)≥u_k(x) for 0≤j<y yields F_k(x+y)−F_k(x)−F_k(y)≥y u_k(x).

## Necessary log-concavity and curvature allowance

For d≥2, j≥1, t≥max(2,j), compare the host whose even branches have sizes t−1,t+1,t,…,t with E_(dt), at target E_(dj). All d pattern branches have j leaves. Their score difference is
S_(dj)(t)−F_j(t)^(d−2)·(F_j(t)^2−F_j(t−1)F_j(t+1)).
Convexity and F_j(t)>0 imply any strictly negative bracket gives an explicit counterexample to the source conjecture. The conjecture thus implies log-concavity of every balanced-host column on its support, and the sharper inequality that its displayed product covers S_(dj)(t). This is a necessary test only. A low-value or vanishing minor involving different target columns is a different condition.
