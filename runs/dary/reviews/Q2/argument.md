# Q2 independent verdict: accept the three stated partial results

The frozen source target is Dossou-Olory and Wagner (2021), Conjecture 1.1, p. 5, with the count convention detailed in source.md. Accepted claims are (i) the ternary first-witness localization including the elementary-ratios and linear improvements, (ii) full ternary optimality for each of widths 13,14,15, (iii) the quadratic-scale growing-arity family, including its stated coarse extension. The whole conjecture remains undecided by these results.

## 1. Ternary localization

Let H=h+zg. For b=1 the child types are h=F_p, g=F_(p+1); for b=2 swap them. The coefficient of z always selects the exceptional one out of three children. Write D_t=H(t+1)^2−H(t)H(t+2). The inward crossing difference is H(m)[H(s+1)H(x−1)−H(s)H(x)]. Canceling H(s)H(x−1) reduces the bracket to H(s+1)/H(s)−H(x)/H(x−1), so the sum of D_t/(H(t)H(t+1)) is exact. At first order the linear coefficient of the quotient product is A_t[K_mix+B_t K_h], where the three numerator log-derivatives have plus signs and the two denominator log-derivatives minus signs. This is a formal derivative at z=0 and all h in these denominators are positive. The loss in contained copies telescopes to Σ W_k(t) on the identical interval s≤t≤x−2. The assumed local pair bound at center t+1 supplies h(ζ)K_mix+g(ζ)K_h≥W_k(t), ζ=floor((t+2)/3). Reversing the child types reverses the degree-three coefficient array and the degree-two determinant array. Thus the same argument covers the original coefficient 2 and K_mix stays unchanged; K_h becomes the other diagonal. Both determinants used on the right are nonnegative.

For s≥32p ceil(sqrt(p)), the far alternative leaves x−s<2s/p+2p. At p≥20 this gives x/s<1.12. Thus s/4≤ζ≤s/2, and ζ≥2p; support of both widths follows from the smaller-width hypotheses by extending the even target. Cloning one leaf and averaging choices gives F_i(u+1)/F_i(u)≥(u+i)/u; deletion gives the upper bound (u+1)/(u+1−i). Dividing these upper/lower bounds in both orders yields step bounds for w=F_(p+1)/F_p and 1/w by C(u)=u(u+1)/(u²−p²). In the reverse direction the sharper denominator is (u+1)^2−p². In particular these are two-sided spread estimates even without monotonicity. On [s,x], log C(u)≤1.01/u+2p²/u² by log(1+y)≤y and p²/s²≤1/(32²p). Its sum is at most 2.02/p+6.02p/s+4p³/s²≤2431/16000<1/6, where sqrt(p)≥4 suffices. Every quotient of two values of either ratio on [s,x] is <6/5, since exp(v)≤1/(1−v) for 0≤v<1. On [ζ,s], telescope (1+1/u), and use −log(1−p²/u²)≤2p²/u² with Σ_(u≥ζ)1/u²≤1/(ζ−1)≤8/s, giving r_ζ≤R r_s, R=4 exp(16p²/s). Therefore B_t≥3min(r)−2max(r)≥max(r)/2≥r_ζ/(2R). This proves the dependency-reduced addendum, in particular the original statement also follows. The original separate monotonic cases give the same weaker estimate correctly.

By monotone counts, A_t≥h(s)^2/h(t). Doubling every leaf by a binary cherry lifts each width-j copy in 2^j ways. Extending the host further preserves these lifted copies, so h(s)≥2^j h(ζ) since 2ζ≤s. Deletion gives log(h(u+1)/h(u))≤2j/s for u≥s. Using j≤p+1≤1.05p and the bound on x−s gives h(t)/h(s)≤exp(4.2+4.2p²/s). The sufficient inequality 2^p≥8 exp(4.2+20.2p²/s) follows from (p−3)log 2≥(p−3)/2≥4.2+(20.2/32)sqrt(p). For the second step bound sqrt(p)≤p/4, check the linear bound at 20, then note that its right slope is 101/640<1/2. Thus A_t≥2R h(ζ), enough for both determinants separately. Each transfer in this near, large-s case offsets its entire within-child loss.

At a least failing host, replacing its primary branches by even hosts weakly improves every term: use smaller-width extremality for crossing copies and same-width extremality at smaller host sizes for contained copies. A least-squared-norm violating root vector cannot admit a weakly improving inward transfer (with gap at least 2). Any far direct-domination case contradicts violation as well; zero/undersized branches have no crossing, covered by superadditivity. The balanced vector is the even host. The remaining least failure must have s<32p ceil(sqrt(p)) and x<(p+1)(s+p)/(p−1/2). Combining n≤3x gives exactly the claimed strict n bound. At a least failing target ≥60, divisibility by 3 is excluded by the earlier mixed-seed theorem. This is a polynomial witness-size theorem conditional on a failure, not a claim that any failure exists or that all those finite tests pass.

## 2. Ternary widths 13–15

For fixed extreme capacities s,x, simply subtract the products at (s,x) from those at (s+1,x−1). The three moving polynomials have coefficients D0=f(s+1)f(x−1)−f(s)f(x), D1=f(s+1)g(x−1)+g(s+1)f(x−1)−f(s)g(x)−g(s)f(x), and D2 of the D0 form using g. On residue b, the crossing change is f(m)D_b+g(m)D_(b−1) with out-of-range terms zero. Once the used D coefficients are nonnegative, the smallest middle capacity s is the worst case by monotonicity. Add exactly F_k(s+1)+F_k(x−1)−F_k(s)−F_k(x). This representation works even when s=m or m=x; slots still distinguish their leaf sets and symmetric type assignments have the stated multiplicities. The submitted interval bounds agree because, for example, D0 = U_f(s)f(x−1)−f(s)U_f(x−1), and both f and U_f are nondecreasing. Negative interval lower coefficients require subdivision rather than replacement of the middle count by its minimum.

I independently counted all even-on-even values by bottom-up summation over actual distinct permutations of three target exponents, calibrated against direct selection and suppression on explicit labeled even hosts for all 91 ordered (k,n) with 1≤k≤n≤13. I then bypassed the interval algorithm and checked every s,x pair individually using the direct product difference. Strict comparability was checked in its original cross-multiplied form x(2p−1)<2 i_max(s+p). For every pair each used D was nonnegative and the total signed change at m=s was nonnegative. The independent pair counts and minimum signed changes were:

| k | s range | exact extreme pairs | smallest signed change |
|---|---:|---:|---:|
| 13 | 4–2559 | 1,414,381 | 2 |
| 14 | 4–2559 | 1,414,381 | 1 |
| 15 | 5–3071 | 536,385 | 21 |

The 3,365,147 pairs were checked in finite_direct.v1.out, exit 0. I separately checked the rational tail test using all distinct pairs of target slots, the exact shifted constants, and the respective s cutoffs 2560, 2560 and 3072. The strict scaled crossing-minus-parent margins exceed 0.436473194, 0.439001056 and 0.593610926, respectively, by exact rational arithmetic (the displayed values are rounded down). At residue zero the maximal occupied width is p rather than p+1, and the mixed slope test is unnecessary; the existing far proof explicitly permits this. At equality in the split cutoff the far argument applies. Thus no tail or boundary escapes coverage. The host induction uses either a direct upper bound, a weakly improving move that decreases squared capacities, or the balanced vector. This proves every ternary host at each of these widths.

## 3. Quadratic-scale family

Take p≥16, d≥64(p+1), k=dp+b, 0≤b<d. The two child widths are stars. For x≤d(p−1), every balanced child of an even host with at most x leaves has at most p−1 leaves. Every star copy therefore crosses its root and picks one leaf from each occupied branch. Consequently F_i is exactly the hierarchical star table on all four moving inputs for i=p,p+1. The earlier coefficientwise inequality applies, and x<k makes the within-loss zero. If instead x>d(p−1) and the far case has been removed, then s/d>(p−1)(p−1/2)/(p+1)−p/d>p−3. Thus h=floor(t/d)≥p−3≥13p/16.

For d' positive entries h or h+1, mean μ, averaging log-products over l-subsets yields l times the mean of log-entry (each entry has incidence l/d'). AM≥GM and the second derivative lower bound of log on [h,h+1] give e_l/binom(d',l)≥μ^l exp(−l/(8h²)), since the two-point variance is ≤1/4. The total loss against μ^l is ≤l/(8h²). In a balanced host increment, the other d−1 slots have mean h+r/(d−1)≥t/d. Apply with l=i and l=i−1 to the crossing counts and increments. Dividing the root constants by the full a_i introduces at most d^(1−i) additional loss. Multiplication by p bounds these losses by 272/1352+1/100<1/4. This justifies F_i(t)≥(1−1/(4p))a_it^i and U_i(t)≥(1−1/(4p))ia_it^(i−1). The shifted star W_i(t) bound loses a factor at most 1+1/(10p) because (1+2/t)^(i−2)≤1/(1−2p/t)≤1+4p/t and t≥d(p−3)≥40p². The upper F_i envelope is used only where the sign requires an upper bound.

On telescoping the two-position exchange, at step t each ordered type pair contributes U_i(t)U_j(s)−W_i(t)F_j(s). For unequal types the two orders have identical static sibling products, permitting averaging. On extracting powers of t/s≥1 the remaining mixed bracket is increasing: its derivative is at least 3p(p+1)(1−1/(4p))²−(p+1)²(1+1/(10p))>0; this follows even at the common worst dimensionless bounds p/(p+1)≥16/17, 1−1/(4p)≥63/64. At t=s the ideal mixed coefficient is (D_p+D_(p+1)−1)/2, including the −1 from the unequal exponents. For equal and mixed types, the normalized lower coefficient divided by p is at least 63/64−1/32−(3/5)(17/16)^2=353/1280>1/4. Static siblings cost at most a factor 2^(2−d) in the resulting lower bound. Therefore each step’s crossing gain is ≥H(p/4)2^(2−d)s^(k−2). This argument also covers a solitary rarer type; one pairs only distinct type assignments that actually exist.

In the comparable region t/s<2 and k/s≤17/13, so (t+k)/(ds)≤4/d. With H=a_k(d^k−d), the shifted parent bound and L_k≤k² give W_k(t)/(H s^(k−2))≤2(p+1)²(4/d)^(k−2)≤2(p+1)²2^(2−k). For k≥dp, d≥3 and p≥16, 2^(k−d)≥2^(3(p−1))≥10p≥8(p+1)²/p; the exponential inequality propagates directly from p=16. The crossing gain thus pays the full within loss. A balanced partition or direct absorption terminates the squared-capacity descent and host induction as above. For 2≤p≤15, the earlier growing-arity condition follows from 256(p+1)^2/(p−1)+2p/((p−1)(p+1))≤256·22+2<8192. The other earlier requirements d≥12 and d≥2(p+1) are immediate. This proves the advertised coarser all-p statement. Sizes of order d² are realized by taking d=64(p+1) with p→∞ and, for instance, b=1.

## 4. Linear improvement for a first ternary failure

I accept the stronger bound from localization/linear.md. At a least failing width k=3p+b≥60, some admissible ternary host with three even primary branches violates the comparison with n<387p(p+1)/(p−1/2)<139k. The leading coefficient of this upper bound relative to k is 129. No assertion of sharpness or of any failure is justified.

Here is why the larger local ratio r_ζ is unnecessary. Since d=3 select the exceptional child type as g. With the fixed middle m, the two local determinant coefficients K_h,K_mix have actual multipliers a[g(m)+C h(m)] and a h(m), respectively. Here a=h(s)h(x−1)/(h(t)h(t+1)), C=r_s+r_(x−1)−r_t−r_(t+1) and r=g/h. Interval spread ≤6/5 implies C≥−(2/5)min(r), hence g(m)+C h(m)≥3g(m)/5. Since ζ≤ceil(x/3)≤s/2 and m≥s, cloning doubles every local leaf to give g(m)≥2^p g(ζ), h(m)≥2^p h(ζ). Also a≥h(s)/h(t)≥exp(−4.2−4.2p²/s) by deletion and x−s≤2s/p+2p. Since p log 2−log 5≥p/2−2≥4.2+4.2p/128 for p≥20, these multipliers dominate g(ζ),h(ζ) separately at s≥128p. This specializes the cited all-arity telescope directly without introducing an unproved all-arity local hypothesis.

For width j≥48, let B_j(t) be the root crossing when its three host branches all have capacity t, and z=ceil(t/3). Expand z physical leaves into triples except for one leaf expanded into the required one, two or three. Any i-subset lifts in ≥3^(i−1) ways, even when a one-leaf expansion is necessary. The two child optimalities give B_j(t)≥3^(j−3) B_j(z) by multiplying the three factors of total degree j. Monotonicity and strong induction on t with H=3^(j−3)−3 give F_j(t)≤B_j(t)/H, since each of the three contained terms is at most B_j(z)/H and the entire root crossing is at most B_j(z). At t=0,1 the assertion is trivial. No same-width optimality is used here.

At a genuine balanced parent N, let C denote crossing, L contained. Positive L implies q=floor(N/3)≥j−1, because every child has size at most q+1. In that case F_i(q+1)/F_i(q)≤(q+1)/(q+1−i)≤2 for every occupied i≤ceil(j/3). Hence C≥B_j(q)≥B_j(q+1)/8 and L≤3B_j(q+1)/H. Thus F_j(N)/C lies in [1,1+e_j], e_j=24/H, provided C>0; this includes L=0. All windows in the proposed induction lie deep enough in support for both j and j+1 and both children.

For j=3v+a the crossing ratio C_(j+1)/C_j is bounded between (3−a)/(a+1) times the minimum and maximum child w_v=F_(v+1)/F_v. Double-count extensions of an a-subset with weights given by products of its w_v factors; common factors F_v cancel. This remains true at a=2 because the coefficient at 3 is the pure next-width product. Factoring w_j into this crossing ratio and the two F/C ratios at the same N bounds the spread across two N by the child spread times (1+e_j)(1+e_(j+1)). Each shrink moves the capacity window to [floor(S/3),ceil(X/3)] and the width to floor(j/3); iterating gives exact rounded endpoints [floor(s/P),ceil(x/P)]. Distinct decreasing widths and their +1 neighbors give cumulative log inflation at most 2Σ_(j≥48) e_j≤144/3^45<1/1000.

For largest power-of-three P with u=floor(p/P)≥16, one has 16≤u≤47. A=floor(s/P)≥128u ensures support at every level, with positive crossing for both widths (each child is at least floor(A/3) at that level, well in excess of its needed width). At the terminal width, two-sided clone/delete bounds give log C(y)≤(1.01+2u²/A)/A for y≥A. For P>1 the terminal relative length is at most (2/p)(1+1/A)+2(u+2)/A. This follows from B−A≤(x−s)/P+2 and p/P<u+1. Since p≥48, A≥127u≥2032, the last display is ≤2897/48768<0.06. Hence the final log spread is <0.06(1.01+94/127)<0.106, and even after adding 1/1000 it remains below 1/6. At P=1 no inflation occurs. The terminal log spread is ≤2.02/20+4/128+2.02/128+4·47/128²=81667/512000<1/6. In both cases exp(1/6)≤6/5. Thus every near comparison with s≥128p admits a suitable inward move. For a minimal violating even-child root we now have s<128p, x<(p+1)(s+p)/(p−1/2) and n≤3x. Finally 129(p+1)/(p−1/2) decreases in p and is <139 already at 20. All cross-width optimalities required in the recursion are strict lower targets of k. Independent exact attenuation diagnostics include all residues, the 47/48 and 143/144 boundaries, and nonzero contained terms.

## Reproduction

Run from the repository root:

    python3 execute.py runs/dary/reviews/Q2/bounded.v2.py --seconds 60 --steps 2000000 < runs/dary/reviews/Q2/input.v1.json
    python3 runs/dary/reviews/Q2/finite_direct.py
    python3 runs/dary/reviews/Q2/archive_controls.v1.py

The first is the compact content-addressed checker of the rational tail margins, domain census, two orientations of the signed identity, and uniform numerical proof constants. The second is the full independent direct check of every extreme pair (not a subsample). The third audits coverage of the original archived jobs and checks the far-branch controls in adversarial.md. The subsequent linear attenuation control is reproduced with python3 runs/dary/reviews/Q2/attenuation_controls.v1.py. All independent runs exited zero; stdout, stderr and status are preserved in versioned files. The full direct check uses ordinary exact Python integers; its code is also reproduced below to keep it inside the content-addressed argument object.

```python
"""Independent CPython replay of every finite boundary pair, no discovery imports."""
from fractions import Fraction
from itertools import combinations, permutations
from math import prod
import json


def assignments(k):
    q,r=divmod(k,3)
    return sorted(set(permutations([q]*(3-r)+[q+1]*r)))


def counts(limit, target):
    patterns={k:assignments(k) for k in range(2,target+1)}
    f=[[0]*(limit+1) for _ in range(target+1)]
    f[0]=[1]*(limit+1)
    f[1]=list(range(limit+1))
    for n in range(2,limit+1):
        q,r=divmod(n,3)
        a,b,c=[q]*(3-r)+[q+1]*r
        for k in range(2,min(n,target)+1):
            f[k][n]=f[k][a]+f[k][b]+f[k][c]+sum(f[i][a]*f[j][b]*f[l][c] for i,j,l in patterns[k])
    return f


def leaf_tree(n, offset):
    if n==1:
        return offset
    q,r=divmod(n,3)
    parts=[]
    for count in [q]*(3-r)+[q+1]*r:
        if count:
            parts.append(leaf_tree(count,offset)); offset+=count
    return tuple(parts)


def induced(tree,chosen):
    if type(tree) is int:
        return 'L' if tree in chosen else ''
    sons=sorted(filter(None,(induced(v,chosen) for v in tree)))
    if len(sons)<2:
        return ''.join(sons)
    return '('+','.join(sons)+')'


def small_controls(f):
    checks=0
    for n in range(1,14):
        host=leaf_tree(n,0)
        for k in range(1,n+1):
            target=induced(leaf_tree(k,0),set(range(k)))
            direct=sum(induced(host,set(a))==target for a in combinations(range(n),k))
            assert direct==f[k][n], (k,n,direct,f[k][n])
            checks+=1
    return checks


def check_column(f,k,S):
    p,b=divmod(k,3)
    high=p+bool(b)
    rows=0
    pairs=0
    extrema=[]
    min_score=None
    fs,gs,parent=f[p],f[p+1],f[k]
    for s in range(p,S):
        x=s+2
        last=None
        # Use the strict far-bound predicate directly, without integer floor division.
        while x*(2*p-1)<2*high*(s+p):
            mid_coefficients=[]
            # Coefficients of the unchanged middle factor. Compute (new−old)
            # products directly. This has no interval bounds or interval subdivision.
            if b in (0,1):
                ff=fs[s+1]*fs[x-1]-fs[s]*fs[x]
                mid_coefficients.append((ff,fs[s] if b==0 else gs[s]))
            if b in (1,2):
                mixed=(fs[s+1]*gs[x-1]+gs[s+1]*fs[x-1]
                       -fs[s]*gs[x]-gs[s]*fs[x])
                mid_coefficients.append((mixed,fs[s] if b==1 else gs[s]))
            if b==2:
                gg=gs[s+1]*gs[x-1]-gs[s]*gs[x]
                mid_coefficients.append((gg,fs[s]))
            assert all(delta>=0 for delta,_ in mid_coefficients),(k,s,x,mid_coefficients)
            change=(parent[s+1]+parent[x-1]-parent[s]-parent[x]
                    +sum(delta*weight for delta,weight in mid_coefficients))
            assert change>=0,(k,s,x,change)
            min_score=change if min_score is None else min(change,min_score)
            pairs+=1; last=x; x+=1
        rows+=1
        if s in (p,S-1):
            extrema.append([s,last,x])
    return {'k':k,'s_rows':rows,'tested_pairs':pairs,'minimum_signed_transfer_at_m_equal_s':min_score,'first_and_last_rows':[e for e in extrema]}


def solve():
    caps={13:2560,14:2560,15:3072}
    limit=max((2*(k//3+bool(k%3))*(S-1+k//3))//(2*(k//3)-1)+1 for k,S in caps.items())
    table=counts(limit,max(caps))
    for row in table[1:]:
        assert all(a<=b for a,b in zip(row,row[1:]))
    return {'table_capacity':limit,'explicit_leaf_subset_controls':small_controls(table),'columns':[check_column(table,k,S) for k,S in caps.items()]}


if __name__=='__main__':
    print(json.dumps(solve(),sort_keys=True))
```
