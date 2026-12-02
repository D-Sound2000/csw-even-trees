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
