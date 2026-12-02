# B. Finite extremality when at most two leaves are omitted

For every integer d≥2 and n≥k≥1 with n−k≤2 the even n-leaf tree is a maximizer of copies of the even k-leaf tree over all d-ary hosts. At d=2 this is covered by the supplied CSW theorem and its private diagonal investigation. For d≥3 we give the following direct proof. All comparisons concern subset counts. The case k=n is immediate. Fix d≥3 throughout. For n≤d the even host is a star, attaining the trivial binomial upper bound for every eligible k.

## One deletion

Let L(t)=c(E_{t−1},E_t) for t≥2. Then L(t)=t for t≤d. For t=dq+r+1≥d+1 with 0≤r<d and s=q+1, the target root has d branches. Exactly r+1 branches of the balanced host have size s (all d when r=d−1); other branches have size q. The only way to realize the target is to delete one leaf from a size-s branch, giving
L(t)=(r+1)L(s).
Indeed no branch in the balanced host can hold all t−1 leaves and a lower-degree restriction at the root cannot match. Thus L≥2, and L(t+1)≤2L(t) for t≥2: within a residue block the ratio is (r+2)/(r+1), and across its end it is L(s+1)/(d L(s)), bounded by strong induction. At t=d the next value is 2.

Induct on n for the extremal inequality. At n≥d+1, a root of degree less than d can only contribute a copy within a single branch, which requires the split 1+(n−1) and contributes at most one. At degree d, all branches must participate. The host partition must add a single leaf to one part of the target partition q^(d−r),(q+1)^r (exponents here mean multiplicities). Adding to a smaller part gives the central partition with at most (r+1)L(s) copies by induction. Adding to a larger part is possible only when r≥1 and gives one exceptional part s+1, for at most L(s+1)≤2L(s)≤(r+1)L(s). This covers all cases.

## Two deletions: balanced counts

Let V(t)=c(E_{t−2},E_t) for t≥3. For n≥d+2 write n−2=dq+r with 0≤r<d, s=q+1≥2. In a balanced host each copy crosses the root (no child of size at least n−2) with d occupied children. Distributing two deletions among them gives
* r≤d−2: V(n)=C(r+2,2)L(s)^2.
* r=d−1: V(n)=V(s+1)+(d−1)L(s+1)L(s).

In the first case delete one leaf in each of two size-s branches. In the second case either delete twice in the unique size-(s+1) branch, or delete once there and once in one of the d−1 size-s branches. Distinct allocations are disjoint.

Three inequalities follow for s≥2:

1. V(s+1)≤L(s)^2.
2. V(s+2)≤3L(s)^2.
3. V(n)≥L(n−1) for n≥d+2.

For (1), at 2≤s≤d use V(s+1)≤C(s+1,2)≤s². For larger s write s=dh+a+1, 0≤a<d, u=h+1. When a≤d−2, the LHS equals C(a+2,2)L(u)^2≤(a+1)^2 L(u)^2. When a=d−1, use (1) recursively at u and L(u+1)≤2L(u) to bound it by (2d−1)L(u)^2≤d² L(u)^2.

For (2), at 2≤s≤d use C(s+2,2)≤3s². For larger s use the same h,a,u. If a≤d−3, the LHS is C(a+3,2)L(u)^2≤3(a+1)^2 L(u)^2. If a=d−2, it is ≤(2d−1)L(u)^2≤3(d−1)^2L(u)^2 by (1). If a=d−1, it is L(u+1)^2≤4L(u)^2≤3d²L(u)^2.

For (3), L(n−1)=(r+1)L(s). For r≤d−2 the first V formula dominates this since L(s)≥2. For r=d−1 the second term alone dominates since L(s+1)≥2.

## Two deletions: general host

For n=d+1 and d=3 the target has two leaves, and every pair works. For n=d+1 and d≥4 the target is the (d−1)-star. The balanced root partition is (2,1,…,1), scoring 2d−1. A root of degree d necessarily has that partition. A root of degree d−1 has either a triple-sized part and singletons, or two size-2 parts and singletons. All root-crossing copies use one leaf per child, giving at most 3 or 4 respectively. A copy within a branch in these two cases requires d=4 and a size-3 branch, contributing at most one extra. A root of degree <d−1 can contribute in at most one branch of size at most d, so gives at most C(d,d−1)=d. This proves the base.

For n≥d+2, induct on n for the two-deletion bound, using the established one-deletion theorem. A copy confined to one child is possible only when the largest child has at least n−2 leaves; that child is unique since n≥5. It contributes at most 1 at size n−2 and at most L(n−1) at size n−1, each ≤V(n). If the root has degree below d, all its copies are of this kind.

For a d-child root, any crossing copy matches all d target branches. Thus each host size is at least q. Put y=#children of size q+2, z=#children of size q+3. Crossing precludes larger sizes. Since two leaves are deleted, each size-(q+2) child requires at least one deletion, each size-(q+3) child at least two. All cases are:

| z,y | Number of size-(q+1) children | Upper bound on crossing copies | Necessary condition |
|---|---:|---|---|
| 0,0 | r+2 | C(r+2,2)L(s)^2 | r≤d−2 |
| 0,1 | r | V(s+1)+r L(s+1)L(s) | all r |
| 0,2 | r−2 | L(s+1)^2 | r≥2 |
| 1,0 | r−1 | V(s+2) | r≥1 |

To obtain the second row, the large child can either lose both leaves and realize E_q, or lose one realizing E_{q+1} and one ordinary size-s child loses one. In every row, a fully selected child gives at most one matching subset. Other factors are bounded by the established one-deletion result or the two-deletion induction on a strictly smaller host.

When r≤d−2, the first bound is the balanced score. Divide the other bounds by L(s)^2; they are at most 1+2r, 4 and 3, respectively, by inequalities (1),(2) and L(s+1)≤2L(s). In their respective admissible ranges each is ≤C(r+2,2). When r=d−1 the second bound is the balanced score. Here L(s+1)^2≤rL(s+1)L(s) since r≥2, and V(s+2)≤L(s+1)^2 by (1) at s+1.

These estimates suffice when contained and crossing copies cannot coexist. Coexistence requires d=3 and the partition (1,1,n−2). A crossing copy then requires at least two singleton target branches, so q=1 and r≤1, i.e. n=5 or 6. For n=5 there are at most three crossing choices and one contained choice, for 4=V(5). For n=6 there are at most C(4,2)=6 crossing choices and one contained choice, for 7≤V(6)=12. This completes the induction.

This proves a family uniform in d and unbounded n. No uniqueness, novelty, formal verification or unrestricted extremality is inferred. The two-deletion extension uses the near-diagonal approach of the earlier binary investigation. The d≥3 case analysis here is Worker B's derivation under Dhruv's research direction.
