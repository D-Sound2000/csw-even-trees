# The three-leaf target in every arity

**Statement.** For every integer d ≥ 2 and n ≥ 3, the even d-ary host on n leaves maximizes the number of copies of the even three-leaf target among all n-leaf d-ary hosts. When d = 2 every triple has the unique three-leaf binary shape. For d ≥ 3 the target is the three-leaf star.

**Provenance.** Independent research branch C, 2026-11-30. The statement under investigation and the root-counting recurrence are from Dossou-Olory and Wagner, Conjecture 1.1 and Lemma 2.1. The incremental estimates, transfer-versus-dominance argument, and partial theorem below were derived by branch C, with no claim of literature priority.

### Root formulation and three estimates

Fix d ≥ 3. Write f(n) for the number of three-stars in the even n-leaf tree and set f(0) = 0. For a vector of d nonnegative integers with at least two nonzero entries, the score
$$
 F(a_1,\ldots,a_d)=\sum_i f(a_i)+e_3(a_1,\ldots,a_d)
$$
counts three-stars in the tree obtained by placing even branches of those leaf sizes below a common root. Here e_j is the elementary symmetric polynomial, and zero entries are empty branches. The formula follows by partitioning triples according to whether their leaves occupy one root branch or three. For a balanced integer vector of total n the score equals f(n). A vector with only one positive entry also has score f(n).

Set u(n) = f(n+1) − f(n), w(n) = u(n+1) − u(n), and b = (d−2)/(2(d+1)). Writing n = dq+r with 0 ≤ r < d, adding one leaf to a smallest branch gives
$$
 u(n) = u(q) + \binom{d-1}{2}q^2+(d-2)qr+\binom r2.
$$
Indeed, the extra root-spanning three-stars are counted by e_2 of the d−1 unchanged branch sizes, of which r have size q+1. This holds for n=0,1 as a direct check with f(0)=f(1)=f(2)=0. The recurrence gives
$$
 w(dq+r)=
 \begin{cases}(d-2)q+r,&r<d-1,\\w(q),&r=d-1.\end{cases}
$$
In particular for all n ≥ 0
$$
 0\le w(n)\le (d-2)(n+2)/d,\qquad u(n)\ge b n(n-1). \tag{1}
$$
The first bound follows from r ≤ d−2 in the first case and induction in the carry case. To check the second including its constants, put h(n)=u(n)−bn(n−1). Substitution gives
$$
 h(dq+r)=h(q)+b(d-1)q+2bqr+(\tfrac12-b)r(r-1).
$$
Every extra term is nonnegative, and h(0)=0.

We also need
$$
 f(y)\le b(y^3-y)/3. \tag{2}
$$
For any d nonnegative real branch sizes of sum m one has
$$
 (b/3)(m^3-\sum_i a_i^3)\ge e_3(a).
$$
After multiplying by 2(d+1), this is equivalent to
$$
 (d-2)\sum_{i\ne j}a_i^2a_j\ge6 e_3(a).
$$
For each unordered triple of indices the sum of its six ordered monomials of the form a_i²a_j is at least six times its product by AM–GM. Sum this over all triples. Induction on the even tree now gives (2), with a leaf contributing zero.

### Balancing or a dominant branch

We prove F(a) ≤ f(n) for every nonnegative integer vector of total n, by strong induction on n. Vectors containing just one positive part and balanced vectors are immediate. Otherwise let x be a largest part, s a smallest part, z the sum of the remaining d−2 parts, and y=n−x=z+s. Then x ≥ s+2 and y ≥ 1. A unit transfer from x to s gains (x−s−1)z in e_3 and loses u(x−1)−u(s) in the branch terms. By summing (1) for w from s through x−2, the loss is at most
$$
 (x-s-1)\,(d-2)(x+s+2)/(2d).
$$
If z is at least this last factor after division by x−s−1, the transfer does not decrease F. It strictly decreases the sum of the squares of the parts. Continue transfers as long as that condition holds. The process reaches a balanced vector or a vector satisfying
$$
 z<(d-2)(x+s+2)/(2d).
$$
In the latter case s ≤ y/(d−1), z ≥ (d−2)y/(d−1), and therefore
$$
 (2d-1)y < (d-1)(x+2),\qquad x>2y-2+y/(d-1). \tag{3}
$$

Write t for the other d−1 parts. Induction at their total y gives
$$
 F(a)= f(x)+\sum_i f(t_i)+e_3(t)+xe_2(t)
 \le f(x)+f(y)+x\frac{(d-2)y^2}{2(d-1)}. \tag{4}
$$
To apply induction, pad t with one zero. The estimate of e_2(t) follows from Cauchy–Schwarz for d−1 coordinates. On the other hand, summing (1) from x through x+y−1 and subtracting (2) gives
$$
 f(x+y)-f(x)-f(y)\ge b\{xy(x+y-2)-y(y-1)\}. \tag{5}
$$
Thus (4) proves the desired bound whenever
$$
 x\ge 2+2y/(d-1)+(y-1)/x. \tag{6}
$$
If y ≥ 4, (3) implies x ≥ 2y−1 ≥ y+3, which implies (6). For y=3, (3) implies x ≥ 6 when d=3 and x ≥ 5 when d ≥ 4. Both imply (6). For y=2, f(y)=0 and e_2(t) ≤ 1 because the parts are integers. Estimate (1) gives f(x+2)−f(x) ≥ 2b x² ≥ x when x≥4, since b≥1/8. The only smaller possible x under (3) is x=3; this forces d≥4, whence b≥1/5 and again 2b x²≥ x. Finally y=1 gives e_2(t)=f(y)=0, and f is nondecreasing by (1). This settles the dominant case and finishes the induction on vectors.

For an arbitrary admissible tree, apply the score inequality at its root and ordinary induction to its branches. Their counts are at most f(a_i), so the tree has at most f(n) copies. Empty branches allow every internal arity from two through d. The even tree attains f(n) by definition.

### Scope

This argument is only for k=3. Its crossing term e_3 depends only on the branch sizes, which makes the additive recurrence possible. For k>d the root-spanning term generally depends on counts of multiple smaller shapes.
