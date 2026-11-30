# The eight- and nine-leaf even ternary targets

**Theorem.** For $k=8$ or $9$, every $n\ge k$ and every admissible $n$-leaf ternary host, the even host attains the maximum number of copies of $E_k^3$.

**Credit.** Branch C2 derived these extension estimates and the finite certificates in response to the coordinator's request on 2026-11-30, using the same three-star estimates and conditional concentration lemma as in ternary-seven.md. Dhruv Soundarapandian selected the problem and directed the research. The original conjecture is due to Dossou-Olory and Wagner.

Use the notation $A,B,u,w,s,m,x,\delta,G$ from ternary-seven.md. In particular $A(j)=\binom j2$, $B(j)$ is the balanced-host count for the ternary three-star, and $u=\Delta B$, $w=\Delta^2B$. Write $H_j(n)=c(E^3_j,E^3_n)$ and $W_j=\Delta^2 H_j$. For the eight-leaf target the crossing term consists of the three placements of branch sizes $(2,3,3)$. For nine leaves the crossing term is a single product of three three-star counts. The three-star theorem and induction again reduce every host to the score for even branches of given sizes.

Treat $k=8$ first, then $k=9$, so the smaller-target hypotheses of ../coordinator/growth.md have been established, using ternary-seven.md at $k=7$. At $k=8$ the concentration threshold is $2(s+2)$, and at $k=9$ it is $3(s+3)/(3-1/2)\le 2(s+2)$. Any branch size below the minimum target branch size gives zero crossing term. Thus a sufficient inward-transfer claim is the same as before:
$$
  s\ge2,\quad s+2\le x\le2s+3,\quad s\le m\le x. \tag{1}
$$
The target count in the smaller branch can vanish for some of the included cases; including them is harmless.

### Two transfer gains

Put $J=B(x-1)u(s)-u(x-1)B(s)$, the change in $B(x)B(s)$ from the transfer. Expanding the crossing terms gives gains
$$
 B(m)G+A(m)J\quad(k=8),\qquad B(m)J\quad(k=9).
$$
With bars denoting averages over $s,\ldots,x-2$ and $\mu=(x+s-2)/2$ their mean, we have
$$
 \frac{J}{\delta}=u(s)\overline{u(t)}-B(s)\overline{w(t)}
 \ge \frac{s(s-1)}{576}
   [9\mu(\mu-1)-8(s+1)(\mu+2)].
$$
This uses the three-star estimates $u(s)\ge s(s-1)/8$, $B(s)\le(s^3-s)/24$, $w(t)\le(t+2)/3$, and $\overline{t(t-1)}\ge\mu(\mu-1)$. The bracket is increasing for $\mu\ge s\ge2$ (its derivative is $18\mu-8s-17>0$). Substitution $\mu=s$ gives $s^2-33s-16$.

Suppose henceforth $s\ge200$. Then
$$
 \frac{J}{\delta}\ge \frac{s^4}{700},\qquad
 \frac{G}{\delta}\ge \frac{s^3}{26},\qquad
 B(m)\ge \frac{s^3}{25},\qquad A(m)\ge \frac{s^2}{3}.
 \tag{2}
$$
For the first inequality, $(199/200)(1-33/200-16/200^2)/576>1/700$. For the second, equation (4) of ternary-seven.md gives $G/\delta\ge s(s-1)(s-9)/24$, and $(199/200)(191/200)/24>1/26$. The third follows from $B(s)\ge s(s-1)(s-2)/24$. All four lower bounds increase with $s$ after normalization by the indicated powers. Therefore the crossing gains divided by $\delta$ are at least
$$
  (1/650+1/2100)s^6\quad(k=8),
  \qquad s^7/17500\quad(k=9).
 \tag{3}
$$

### Upper bounds for loss

With $a=\lceil t/3\rceil$, for every $t\ge0$,
$$
 W_8(t)\le \frac7{384}(a+1)^6,\qquad
 W_9(t)\le \frac1{1536}(a+1)^7.
 \tag{4}
$$
For $t=3q+r$ with $r=0,1$, consecutive leaf increments are in two distinct smallest branches. If $L(j)=A(j)+zB(j)$, the root contribution to $W_8$ or $W_9$ is the degree two or three coefficient of $(q+u(q)z)^2L(q+r)$. These are
$$
 u(q)^2 A(q+r)+2q u(q)B(q+r),\qquad u(q)^2 B(q+r)
$$
respectively. The inequalities $u(q)\le(q+1)^2/8$, $A(v)\le v^2/2$, $B(v)\le v^3/24$, and $q,q+r\le a$, give (4) since $1/128+1/96=7/384$.

At $r=2$ the changed child can be the same for both increments and $a=q+1$. The root contribution to the second difference is the relevant coefficient of $(1+w(q)z)L(a)^2$. Thus
$$
 W_8(t)=W_8(q)+B(a)^2+2w(q)A(a)B(a),\qquad
 W_9(t)=W_9(q)+w(q)B(a)^2.
$$
Using $w(q)\le(a+1)/3$, the root contributions are at most $(a+1)^6/64$ and $(a+1)^7/1728$, respectively. For $a\ge2$, the argument in the inductive bound obeys $\lceil q/3\rceil+1\le 2(a+1)/3$, from $\lceil(a-1)/3\rceil\le(a+1)/3$. Since $(2/3)^6<1/7$ and $(2/3)^7<1/9$, the recursive terms occupy at most $1/7$ and $1/9$ of the respective right sides of (4). The root bounds occupy the complementary fractions $6/7$ and $8/9$. At $a=1$ both second differences vanish directly. This proves (4).

For a transfer satisfying (1), every $s\le t\le x-2$ has $\lceil t/3\rceil+1\le(x+3)/3\le(2s+6)/3\le(17/25)s$ when $s\ge200$. It follows by exact rational comparison that
$$
  \tfrac7{384}(17/25)^6<1/500<1/650+1/2100,\qquad
  \tfrac1{1536}(17/25)^7<1/17500.
$$
The within-branch loss is the sum of $W_k(t)$ over $\delta$ such indices $t$. Hence (3) pays this loss for each target.

### Finite remainder

For $2\le s\le199$, family.py tabulates $B,H_8,H_9$ from the exact root recurrence up to the maximum branch argument. For each $s+2\le x\le2s+3$, it first checks $G,J\ge0$ and then compares the two exact net gains at $m=s$ to zero. Since $A(m),B(m)$ are nondecreasing, this suffices for every integer $m$ in the required interval. The eight disjoint input ranges and their outputs are family-{input,output}-*.json. All comparisons passed. The least eight-leaf gain is 1 and the least nine-leaf gain is 0.

As in ternary-seven.md, every smooth transfer decreases the sum of squares and the far alternative already bounds the current score. Thus each root vector is bounded by its even-host score. Induction on arbitrary hosts, including roots with two children, proves both statements.
