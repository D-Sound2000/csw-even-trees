# The seven-leaf even ternary tree is extremal at each host size

**Theorem.** For every $n\ge7$ and every rooted, unordered ternary tree with $n$ leaves and all internal degrees two or three, the number of induced copies of $E^3_7$ is at most $c(E^3_7,E^3_n)$.

**Credit.** The source conjecture is due to Dossou-Olory and Wagner. Dhruv Soundarapandian authorized and directed this all-arity investigation. Branch C2 derived the seven-leaf estimates and finite certificate on 2026-11-30, using its earlier three-star theorem and the coordinator's growth and concentration lemmas.

### Root score and ranges

Write $A(n)=\binom n2$, $B(n)=c(E^3_3,E^3_n)$, and $H(n)=c(E^3_7,E^3_n)$, with value zero at zero. Write $\Delta g(n)=g(n+1)-g(n)$. Set $u=\Delta B$ and $w=\Delta^2 B$. For every triple of branch sizes $a,b,c$, the even-branch root score is
$$
 \sum_{i\in\{a,b,c\}}H(i)+B(a)A(b)A(c)+A(a)B(b)A(c)+A(a)A(b)B(c),
 \tag{1}
$$
where the sum is over the three positions with multiplicity. This is because the target root has branches of sizes $2,2,3$, the last a star. For arbitrary branches their pair counts are exactly $A(i)$ and their star counts are at most $B(i)$ by the all-star theorem. Thus induction on host size reduces the theorem to showing (1) at most $H(a+b+c)$ for every tuple.

Sort the three parts as $s\le m\le x$. Balanced tuples attain equality. If $s<2$, all crossing products vanish and superadditivity of $H$ settles (1). Otherwise $x\ge s+2$ is the only case to address; set $\delta=x-s-1$. The concentration lemma in ../coordinator/growth.md applies with $d=3,p=2,i_{\max}=3$, since the smaller targets 1 through 6 have already been proved extremal by ../C/star-proof.md and ../C/one-or-two-proof.md. Its threshold is $x\ge2(s+2)$. Under this condition, either transfer from $x$ to $s$ is nondecreasing for (1), or the present score is already at most $H(a+b+c)$. Thus it suffices to show a nondecreasing transfer for
$$
 s+2\le x\le 2s+3,\qquad s\le m\le x. \tag{2}
$$
At each accepted transfer the sum of squares decreases, so the resulting chain is finite.

### Bounds for the three-star count

By ../C/star3-proof.md specialized to $d=3$,
$$
 s(s-1)/8\le u(s),\quad 0\le w(s)\le(s+2)/3,\quad B(s)\le(s^3-s)/24.
 \tag{3}
$$
Summing the lower bound for $u$ gives $B(s)\ge s(s-1)(s-2)/24$. Also $u(s)\le s(s+2)/8$. To verify this last estimate, substitute the bound for $u(q)$ in $u(3q+r)=u(q)+q^2+qr+\binom r2$. The claimed upper numerator minus the resulting numerator, after multiplying by eight, is $(4-2r)q+3r(2-r)\ge0$.

### Transfer in the crossing part

The change from transferring one leaf from $x$ to $s$ in the crossing terms in (1) is
$$
 \delta B(m)s(x-1)/2 + A(m)G,
$$
where
$$
 G=A(x-1)u(s)-(x-1)B(s)+sB(x-1)-u(x-1)A(s).
$$
These identities follow by expanding the three products, including $A(x-1)A(s+1)-A(x)A(s)=\delta s(x-1)/2$. With an overbar denoting the average over integers $t=s,\ldots,x-2$, the mixed term satisfies
$$
 G/\delta=\tfrac{x+s-2}{2}u(s)-A(s)\overline{w(t)}+s\overline{u(t)}-B(s).
$$
Indeed the relevant telescoping sums have exactly $\delta$ terms. Bound the first, second and fourth terms by (3) and apply $\overline{u(t)}\ge\overline{t(t-1)}/8$. Since $\overline{t}=(x+s-2)/2$ and $t=s+i$ for $i=0,\ldots,\delta-1$, this yields
$$
 G/\delta\ge \frac{s}{48}
 [\,2s^2-25s+21+(5s-5)\delta+2\delta^2\,].
 \tag{4}
$$
For $\delta\ge1$ and $s\ge9$ the bracket is at least its value $2(s-1)(s-9)$ at $\delta=1$. Hence the crossing gain per transferred-unit factor $\delta$ is at least
$$
 B(m)s(x-1)/2\ge s^2(s-1)(s-2)(x-1)/48. \tag{5}
$$

### Paying for the within-branch loss

For $t\ge0$, set $a=\lceil t/3\rceil$. Then
$$
 \Delta^2 H(t)\le (a+1)^5/6. \tag{6}
$$
To prove this, put $t=3q+r$ and let $L(i)=A(i)+zB(i)$. The root-spanning term is $[z]\prod_i L(i)$. If $r<2$, successive even-host increments enter different smallest branches, and direct differencing gives
$$
 \Delta^2 H(t)=q^2 B(v)+2q u(q)A(v), \qquad v=q+r\le a .
$$
Using (3), the upper bound on $u$, and $q,v\le a$ gives $q^2 B(v)\le(a+1)^5/24$ and $2q u(q) A(v)\le(a+1)^5/8$. In the latter term use $u(q)\le(q+1)^2/8$ and $A(v)\le v^2/2$.

At $r=2$ the sibling sizes stay $a=q+1$ across the carry. The next increment changes the same branch. Since $\Delta^2 L(q)=1+zw(q)$,
$$
 \Delta^2 H(t)=\Delta^2 H(q)+2A(a)B(a)+w(q)A(a)^2.
$$
The last two terms together are at most $a^5/24+(a+1)a^4/12\le(a+1)^5/8$. For the induction term, if $a\ge2$, $\lceil (a-1)/3\rceil+1\le3(a+1)/4$; this follows from $\lceil(a-1)/3\rceil\le(a+1)/3$ for $a\ge2$. Since $(3/4)^5<1/4$, induction bounds the first term by $(a+1)^5/24$. At $a=1$ both sides of the claimed estimate can be checked directly from $H(0)=H(1)=H(2)=H(3)=H(4)=0$. This proves (6).

For $s\le t\le x-2$ we have $\lceil t/3\rceil+1\le(x+3)/3$. The within-branch loss upon transfer is $\Delta H(x-1)-\Delta H(s)=\sum_{t=s}^{x-2}\Delta^2 H(t)$, so its per-$\delta$ upper bound is $(x+3)^5/1458$. Now if $s\ge30$ and (2) holds, $x+3\le 11x/10$ and $x+3\le11s/5$. Consequently
$$
 \frac{(x+3)^5}{1458}
 \le\frac{(11/10)(11/5)^4}{1458}\,xs^4
 <\frac{xs^4}{56}
 <\frac{s^2(s-1)(s-2)(x-1)}{48}.
$$
For the last inequality use $(1-1/30)^2(1-2/30)>6/7$ and $x\ge s$. Equation (5) pays the loss.

### Remaining finite comparisons

When $2\le s\le29$ there are 490 pairs $s+2\le x\le 2s+3$ and 6,426 triples with $s\le m\le x$. The self-contained integer calculation in finite.py evaluates $A,B,H$ from their exact balanced recurrences through $x+1\le62$. For each triple it expands the preceding crossing and within-branch changes and compares the resulting integer to zero. The least net gain was 4, with no negative result. The input and output are finite-input.json and finite-output.json. Its finite loops can be checked directly, or reproduced using the bounded runner in the repository. Thus all transfers in (2) are nondecreasing, completing the required vector induction and the all-host theorem.
