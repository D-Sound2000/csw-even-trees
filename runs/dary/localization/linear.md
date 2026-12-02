# A linear bound for a first ternary counterexample

If some ternary target fails and k=3p+b≥60 is the least failing width, then b is 1 or 2 and some violating even-child root has
$$
 n < 387p(p+1)/(p-1/2).
$$
In particular n<139k for every such k, and the asymptotic upper ratio n/k is 129. This replaces the O(k^{3/2}) bound by O(k). It is a rigorous localization of a potential counterexample; it supplies no universal extremality claim inside the cutoff. The coordinator and S2 independently identified the terminal ratio recursion. The explicit 128p bound and this argument are due to the coordinator.

Use the already-proved positive local ternary determinants at p under smaller target extremality. From localization/all-arity.md it suffices that on a non-far root s≤m≤x, s≥128p, the ratio of the maximum to minimum of w_p=F_(p+1)/F_p on [s,x] is at most 6/5, and that the factor for the larger middle capacity pays the within cost. The geometric amplification in all-arity.md uses just 2^p≥5 exp(4.2+4.2p²/s); for s≥128p and p≥20 this holds, since p log 2−log 5≥p/2−2≥4.2+4.2p/128. The near root has x−s≤2s/p+2p and x/s≤1+2/p+2/128<1.12. Hence a local sibling capacity ≤ceil(x/3) is at most s/2. All other telescope, middle coefficient and minimum-squared-parts steps of that proof are unchanged. We now prove the required ratio bound.

## Attenuation of the within terms

For a width j≥48 write j=3v+a. Let B_j(u)=[z^a](F_v(u)+zF_(v+1)(u))^3, the number of crossing assignments using three identical capacities. For t≥1, z=ceil(t/3), and any i≥1, extremality at width i gives F_i(t)≥3^(i−1)F_i(z). To see this, expand each of the z leaves into three leaves, except possibly a distinguished leaf expanded into one or two to match t. Any selected i-subset of the z leaves lifts in at least 3^(i−1) ways; a one-leaf expansion is the unchanged leaf. Therefore B_j(t)≥3^(j−3)B_j(z). With H_j=3^(j−3)−3 the balanced-root recurrence yields F_j(t)≤B_j(t)/H_j by induction on host t: the three contained terms together are ≤3B_j(z)/H_j and crossing ≤B_j(z). t=0,1 are zero. This uses only the two child target optimalities, even when the next width is divisible.

At a balanced parent of size N let C_j denote its crossing count and L_j its within count. When L_j>0, q=floor(N/3)≥j−1, hence by deletion F_i(q+1)/F_i(q)≤(q+1)/(q+1−i)≤2 for both child sizes i≤ceil(j/3) (for a=0 only i=v enters B_j). Thus C_j≥B_j(q)≥B_j(q+1)/8, while L_j≤3B_j(q+1)/H_j. Whenever C_j>0,
$$1≤F_j(N)/C_j≤1+e_j,\qquad e_j=24/H_j.$$
If L_j=0 this is immediate. All windows used below lie well inside positive support.

At widths j and j+1 their crossings are adjacent coefficients of the *same* product of three linear polynomials; at a=2 the top coefficient corresponds to the next divisible target. For positive child ratios, dividing the two adjacent elementary symmetric polynomials bounds C_(j+1)/C_j between lambda times the least and greatest w_v at the three capacities, with lambda=(3−a)/(a+1). This follows by counting extensions of an a-subset by one unused index. Regardless of monotonicity, the spread max(w_j)/min(w_j) over a capacity interval [S,X] is at most (1+e_j)(1+e_(j+1)) times the spread of w_v on [floor(S/3),ceil(X/3)]. The factors lambda cancel. Only apply this inequality for j≥48.

## A bounded terminal width

Let P be the largest power of 3 for which u=floor(p/P)≥16. Then 16≤u≤47. Successive floor/ceil divisions give the terminal capacity interval [A,B]=[floor(s/P),ceil(x/P)] (when P=1 these are exactly s,x). Every width above this terminal is ≥48 and all recursive capacities exceed their child width, since the starting ratio s/p≥128. More explicitly floor(s/Q)≥128 floor(p/Q) for every power Q on the trajectory. The total logarithmic spread added by all error factors is ≤2 sum_(j≥48) e_j <1/1000, by H_j≥3^(j−3)/2 and geometric summation. A width j or j+1 occurs at most twice in this sum bound.

At terminal width u, both directions of each ratio w_u(y+1)/w_u(y) are bounded by y(y+1)/(y²−u²), by deletion/cloning as in elementary-ratios.md. For y≥A≥127u this gives a logarithmic bound at most (1.01+2u²/A)/A. In case P>1, p≥48, u≤47, A≥127u≥2032. Since s/P<A+1 and p/P<u+1,
$$ (B−A)/A≤(2/p)(1+1/A)+2(u+2)/A<0.06.$$
(The last follows using u≥16 and the stated A.) Thus the terminal logarithmic spread is <0.06(1.01+94/127)<0.106. Including all preceding levels gives <1/6.

When P=1, 20≤p=u≤47. Now no error factors occur, and the terminal logarithmic spread is at most
$$ (2/p+2/128)(1.01+2p/128)≤2.02/20+4/128+2.02/128+4(47)/128^2<1/6.$$
Exponentiating gives the required spread ≤6/5. This excludes s≥128p. The remaining non-far root satisfies n≤3x<3(p+1)(128p+p)/(p−1/2), as asserted. Smaller target widths have the independently accepted finite conditional cutoff. Every lower-width premise here is strictly less than the target k. The assertion is about the existence of a bounded witness if there is any failure, not an upper bound on the size of every violating tree.
