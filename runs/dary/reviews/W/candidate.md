# Finite extremality of every star target

**Theorem.** Fix integers $d\ge k\ge3$. For every $n\ge k$, the even $d$-ary tree $E_n^d$ maximizes the number of induced $k$-leaf stars among all $n$-leaf rooted trees with internal arities in $\{2,\ldots,d\}$. For $k=1,2$ every host has the same count. These statements establish Conjecture 1.1 when $k\le d$.

**Provenance.** Branch C derived this argument on 2026-11-30. The target and basic recurrence are from Dossou-Olory and Wagner, Conjecture 1.1 and Lemma 2.1. This argument generalized a previous direct cubic estimate in the same branch. No claim of literature priority is made.

Let $e_j(v)$ be the $j$th elementary symmetric polynomial in the entries of $v$. Set $f(n)=c(E_k^d,E_n^d)$ and $f(0)=0$. For any vector $v$ of $d$ nonnegative integer branch sizes, put $F(v)=\sum_i f(v_i)+e_k(v)$. This counts stars in a host with even branches of those sizes. A star sits inside one branch or has one leaf in each of $k$ distinct branches. For balanced $v$ of total $n$, $F(v)=f(n)$, including the one-leaf case. Trailing zeros represent absent branches.

### Growth of the even-host count

Put $u(n)=f(n+1)-f(n)$ and $w(n)=u(n+1)-u(n)$. For $n=dq+r$, $0\le r<d$, let $A(n)$ be a vector with $d-1$ entries, $r$ of size $q+1$ and the others of size $q$. Comparing consecutive balanced splits by enlarging one smallest part gives
$$
 u(n)=u(q)+e_{k-1}(A(n)).
 \tag{1}
$$
For $r<d-1$, take consecutive increments in different smallest parts. The single changed entry of $A(n)$ gives $w(n)=e_{k-2}(B)$ where $B$ has $d-2$ entries, $r$ equal to $q+1$ and the remainder equal to $q$. For $r=d-1$ the two sibling vectors in (1) coincide, giving $w(n)=w(q)$. Hence
$$
 0\le w(n)\le \binom{d-2}{k-2}\lceil n/d\rceil^{k-2}.
 \tag{2}
$$
This follows directly off a carry and by induction on a carry, with $w(0)=0$. In particular $u$ is nonnegative and nondecreasing.

The stronger assertion $u(a+b)\ge u(a)+u(b)$ holds for all $a,b\ge0$. Induct on $a+b$, the zero cases being immediate. If the residues modulo $d$ sum to at most $d-1$, arrange the larger entries of $A(a)$ and $A(b)$ in disjoint positions. Their coordinatewise sum is $A(a+b)$ up to permutation. Every monomial in $e_{k-1}$ is superadditive under addition of nonnegative vectors, by expanding its product. In the carry case, write the residues as $r_a,r_b$ and arrange their larger entries with union of all $d-1$ positions. Exactly $r_a+r_b-(d-1)>0$ positions overlap. From one overlapping position $j$ subtract one after adding the vectors. This produces $A(a+b)$, since exactly $r_a+r_b-d$ positions remain at the larger size. The modified entry is at least both original entries as both are positive. For a monomial containing $j$, the product over the other $k-2\ge1$ entries of their sums is at least the sum of the corresponding two products. Multiplying by the modified entry therefore bounds the two original full products in sum. Monomials excluding $j$ satisfy the ordinary expansion bound. This proves superadditivity of the second term of (1). For the first term use induction on the two quotients and monotonicity of $u$, since the new quotient is their sum or their sum plus one. Thus
$$
 f(x+y)-f(x)-f(y)=\sum_{j=0}^{y-1}(u(x+j)-u(j))\ge y u(x).
 \tag{3}
$$

### Integer root comparisons

We prove $F(v)\le f(n)$ for every nonnegative vector of total $n$, by strong induction on $n$. The balanced vector and a vector of support at most one satisfy equality. In all other cases, choose a largest part $x$ and smallest part $s$ with $x-s\ge2$. Denote the remaining $d-2$ parts by $m$, and let $t$ consist of $s$ and $m$, with $y=\sum_i t_i=n-x\ge1$. Transferring one unit from $x$ to $s$ gains
$$
  (x-s-1)e_{k-2}(m)
$$
in $e_k$ and loses $u(x-1)-u(s)=\sum_{j=s}^{x-2}w(j)$ in the branch sum. If the net change is nonnegative, perform this transfer and repeat. The sum of squares of the parts strictly decreases. A balanced vector or a transfer with negative net change eventually occurs.

In the latter case we must have $s<\lceil(x-2)/d\rceil$. Indeed, otherwise (2) implies each $w(j)\le\binom{d-2}{k-2}s^{k-2}\le e_{k-2}(m)$, because all entries of $m$ are at least $s$. Consequently $ds\le x-3$, which for $d\ge3$ gives $x-s-1\ge x/2\ge x/(k-1)$. Using nonnegativity and monotonicity of $u$, a strictly losing transfer implies
$$
 e_{k-2}(m)<\frac{u(x-1)-u(s)}{x-s-1}\le \frac{(k-1)u(x)}x.
$$
The identity $(k-1)e_{k-1}(t)=\sum_i t_i e_{k-2}(t\setminus t_i)$ now gives
$$
 x e_{k-1}(t)\le \frac{xy}{k-1}e_{k-2}(m)\le y u(x).
$$
Here removing a smallest entry $s$ maximizes $e_{k-2}$ of the remaining entries. The induction hypothesis on $t$, padded by one zero to length $d$, gives $\sum_i f(t_i)+e_k(t)\le f(y)$. Hence
$$
 F(v)\le f(x)+f(y)+x e_{k-1}(t)\le f(x+y)
$$
by (3). This finishes the vector induction. Finally apply the vector inequality and induction to each branch of an arbitrary host to prove its copy count at most $f(n)$. The even host attains this value by definition.
# Finite extremality when every target branch has one or two leaves

**Theorem.** Let $d\ge3$, $d<k\le2d$, and $n\ge k$. For every admissible $d$-ary host $T$ with $n$ leaves, $c(E_k^d,T)\le c(E_k^d,E_n^d)$. The target has $d$ branches, of which $r=k-d$ are cherries and $d-r$ are single leaves. No restriction is placed on host internal arities beyond the source convention.

**Provenance.** Branch C derived this on 2026-11-30 from its star-target proof. The underlying target and root-decomposition formula are due to Dossou-Olory and Wagner. The polynomial reduction uses the fact that each pair of leaves induces the unique cherry. No claim of literature priority is made.

Use $z$ as a formal indeterminate. All polynomial inequalities below are coefficientwise. Write $L(a)=a+\binom a2 z$ for $a\ge0$, so $L(0)=0$. With $f(n)=c(E_k^d,E_n^d)$, $f(0)=0$, and nonnegative integer branch sizes $a_i$, define
$$
 P(a)=[z^r]\prod_{i=1}^d L(a_i),\qquad F(a)=\sum_i f(a_i)+P(a).
$$
The coefficient chooses the target cherry positions, with an unordered pair in each chosen branch and one leaf elsewhere. Thus $F$ is the exact root score for even branches. The crossing term is zero whenever the host root has fewer than $d$ branches. Balanced splits give $F(a)=f(\sum_i a_i)$.

### Finite differences

Put $u(n)=f(n+1)-f(n)$ and $w(n)=u(n+1)-u(n)$. If $n=dq+h$ with $0\le h<d$, let $A(n)$ contain $h$ entries $q+1$ and $d-1-h$ entries $q$. Then
$$
 u(n)=u(q)+[z^r](1+qz)\prod_{v\in A(n)}L(v).
 \tag{1}
$$
Indeed, $L(q+1)-L(q)=1+qz$. If $h<d-1$, then
$$
 w(n)=[z^r](1+qz)^2\prod_{v\in B(n)}L(v), \tag{2}
$$
where $B(n)$ contains $h$ copies of $q+1$ and $d-2-h$ copies of $q$. If $h=d-1$, then
$$
 w(n)=w(q)+[z^r]zL(q+1)^{d-1}. \tag{3}
$$
The reason is that the sibling vectors are identical across the carry. In particular $w(n)\ge0$ by induction, and $u$ is nonnegative and nondecreasing.

A convenient envelope valid for every $t\ge0$ is
$$
 w(t)\le [z^r](1+az)^2 L(a)^{d-2},\qquad a=\lceil t/d\rceil.
 \tag{4}
$$
For (2) this follows immediately. In (3), $a=q+1$ and $v=\lceil q/d\rceil$ satisfies $2v\le a$ because $d\ge3$. Applying the induction bound to $w(q)$ and then $L(v)\le L(a)$, it suffices that
$$
 (1+vz)^2+z L(a)\le(1+az)^2.
$$
The linear bound is $2v+a\le2a$, and the quadratic bound is $v^2+\binom a2\le a^2$. Both follow from $2v\le a$. The base case is $w(0)=0$.

We have $u(a+b)\ge u(a)+u(b)$, by induction on $a+b$. Zero cases are immediate. In (1), align the large entries in the two sibling vectors disjointly when the residues sum to at most $d-1$, so the new sibling vector is their coordinatewise sum. If the residues sum to at least $d$, align so the union of large-entry positions is all $d-1$ coordinates, and subtract one from one overlapping coordinate $j$ after summing. The resulting vector is $A(a+b)$ up to permutation. Without the subtraction, $L(A_i+B_i)\ge L(A_i)+L(B_i)$ for each coordinate. With the subtraction, $A_j,B_j\ge1$, so $L(A_j+B_j-1)$ dominates both $L(A_j)$ and $L(B_j)$. In the rest of the product there is at least one other sibling coordinate, since $d\ge3$. Expanding that product at the summed values bounds the sum of the two original products of those remaining coordinates. Multiplying by the modified factor proves that the sibling product still dominates the sum of its two originals. The multiplier $1+\lfloor(a+b)/d\rfloor z$ dominates both original multipliers. Finally, for the $u(q)$ term in (1), use the induction hypothesis on the quotients and monotonicity to allow their carry. This proves superadditivity of $u$. In particular,
$$
 f(x+y)-f(x)-f(y)=\sum_{j=0}^{y-1}\{u(x+j)-u(j)\}\ge y u(x). \tag{5}
$$
In particular $f$ is superadditive.

### Root transfers

We prove $F(a)\le f(\sum_i a_i)$ for every integer branch vector. If some entry vanishes, $P=0$ and superadditivity of $f$ settles this vector. Balanced vectors give equality. Otherwise choose a largest entry $x$ and a smallest $s$ with $x\ge s+2$, so $s\ge1$. Put $\delta=x-s-1$, let $m$ denote the $d-2$ other entries, and put $y=s+\sum m_i$. A transfer of one unit from $x$ to $s$ increases the root coefficient by
$$
 \delta[z^r]K(x,s)\prod_{i\in m}L(i),
 \qquad K(x,s)=1+\tfrac{x+s-2}{2}z+\tfrac{s(x-1)}2z^2. \tag{6}
$$
This is the expansion of $L(x-1)L(s+1)-L(x)L(s)$ divided by $\delta$. The loss in the branch sum is $u(x-1)-u(s)=\sum_{j=s}^{x-2}w(j)$. Perform a transfer if its net change is nonnegative. This strictly reduces the sum of squares of the parts. It remains to bound vectors whose transfer loses.

**Near case.** In fact the transfer cannot lose when $\delta<x/(d-1)$. Indeed this implies $s\ge\lfloor x/2\rfloor$. For $s\le t\le x-2$, every entry of $B(t)$ in (2) is at most $\lceil(x-2)/d\rceil\le s$. The $q$ in (2) is at most $p=\lfloor(x-1)/d\rfloor$. In the carry case (4) gives the same bound with $a=(t+1)/d\le p$ and all its $L$ arguments at most $s$. The following coefficientwise estimate completes the comparison with (6):
$$
 (1+pz)^2\le K(x,s).
$$
For the quadratic term, $s\ge p$ and $x-1\ge 2p$ imply $s(x-1)\ge2p^2$. For the linear term we need $x+s-2\ge4p$. Since $p\le\lfloor(x-1)/3\rfloor$ and $s\ge\lfloor x/2\rfloor$, it is enough that
$$
 x+\lfloor x/2\rfloor-2\ge4\lfloor(x-1)/3\rfloor.
$$
For $x\ge7$ this follows from $\lfloor x/2\rfloor\ge(x-1)/2$ and $\lfloor(x-1)/3\rfloor\le(x-1)/3$. For $x=3,4,5,6$ the left sides are respectively $2,4,5,7$, and the right sides $0,4,4,4$. These cover all $x$ since $x\ge s+2\ge3$. Thus for every $t$ in the loss sum, $w(t)\le[z^r]K(x,s)\prod_{i\in m}L(i)$, and the transfer cannot lose.

**Far case.** Suppose the transfer loses. Then $\delta\ge x/(d-1)$. For positive $x,s$ we have
$$
 L(x)L(s)\le xs K(x,s).
$$
The constant and linear coefficients are equal and the quadratic bound is $(x-1)(s-1)/4\le s(x-1)/2$. Therefore a losing transfer gives
$$
 \frac{\delta}{xs}P(a)\le \delta[z^r]K(x,s)\prod_{i\in m}L(i)
 <u(x-1)-u(s)\le u(x).
$$
Consequently $P(a)\le (xs/\delta)u(x)\le (d-1)s\,u(x)\le y u(x)$. Superadditivity of $f$ bounds the sum of all branch scores except $f(x)$ by $f(y)$. Equation (5) then gives $F(a)\le f(x)+f(y)+y u(x)\le f(x+y)$. This proves the root comparison in every case.

For any arbitrary host use induction on its number of leaves. Its root-spanning count equals $P(a)$ regardless of its branch shapes, since all leaf pairs induce cherries. Its within-branch contributions are bounded by the $f(a_i)$. The root comparison completes the induction, and the even host attains equality.
