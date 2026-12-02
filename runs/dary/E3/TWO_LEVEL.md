# Seven occupied cells when the two-level grid has only two consecutive capacities

**Claim.** Fix ternary width k=3p+b with p≥3, 0≤b≤2. In a cyclic three-by-three regrouping of even primary branches, assume all nine grandchild capacities are either t or t+1. The number of qualifying subsets meeting exactly seven of these nine cells cannot decrease after transposition. The only assumed extremality results are those for the widths of the individual selected single-cell patterns, namely children and grandchildren of the target (all smaller than k). The claim is a conditional component in a least-failing-target induction, and does not yet treat the other cell layouts. The proof was derived by AI worker E3 in response to Dhruv Soundarapandian's instruction to pursue ternary induction and the coordinator's seven-occupied-cell order.

Seven means one primary branch uses one cell for its entire h-leaf pattern, while each of the other two uses every cell for its three light child patterns. Put q=floor(p/3)≥1. For a fixed heavy width h∈{p,p+1} each full row has c or e large light widths, i.e. widths q+1 instead of q. They differ by at most one, 0≤c,e≤3; each full width 3q+c is at most h+1. The c=3 case permits carrying into three equal large widths. When c=e count one ordering instead of two.

Write P_c(r) for the full count in a row having r high-capacity cells, and J(r)=3H+rD for the one-cell count, with H=F_h(t), D=F_h(t+1)−F_h(t). Each assigned pair of full rows contributes a product of P's. The cyclic rearrangement balances the three numbers of high cells (if some original row has three high cells it adds one to every column). It suffices to show that each of (0,2)→(1,1), (1,3)→(2,2), (0,3)→(1,2) does not decrease the seven-count with the third row fixed. These transfers suffice for every integer triple in [0,3].

**Terms where the fixed row supplies the heavy.** Set l=F_q(t+1)/F_q(t), u=F_{q+1}(t+1)/F_{q+1}(t), and d=u−l. Initially suppose all four light counts are positive. Interpret P_c(r)/P_c(0) as the mean of the product in r positions sampled without replacement from three values, c of which equal u and 3−c equal l. Thus its four values as r goes 0..3 are
1;
l+cd/3;
l²+2cld/3+c(c−1)d²/6;
l³+cl²d+c(c−1)ld²/2+c(c−1)(c−2)d³/6.

For (0,2) the change in the sum of the two ordered full-row products, divided by P_c(0)P_e(0), is C d², where C=2ce/9−[c(c−1)+e(e−1)]/6. For equal c=e the count actually used is half this expression. C≥0 for every allowed (c,e). The (1,3) comparison follows by exchanging high and low capacities, using reciprocals l,u in the same calculation. For (0,3) the gain is 2C l d²+G d³ with
G=[ce(e−1)+ec(c−1)]/18−[c(c−1)(c−2)+e(e−1)(e−2)]/6.
Interchange light types when necessary (c→3−c,e→3−e,l↔u) so d≥0. For the seven unordered choices 00,01,11,12,22,23,33 the respective 9C values are 0,0,2,1,2,0,0 and 9G values are 0,0,0,1,4,0,0. This proves the claim for arbitrary positive light counts and hence for nonnegative counts by continuity of the original polynomials. The high/low swap in this paragraph uses only positivity and imposes no TP2 condition.

**Terms where the heavy moves.** Up to the nonnegative full count on the fixed row and the relevant assignment multiplicity, the compared expression is J(r)P_c(s)+J(s)P_c(r) for one full type c. Write V_r=P_c(r+1)−P_c(r) and L_r=V_{r+1}−V_r. Their signs and the sign of the third difference are all nonnegative by expanding products with a common nonnegative light increment. The gains for (0,2) and (1,3) are 2D V_0−3H L_0 and 2D V_1−(3H+D)L_1. The gain for (0,3) is the sum of these two plus D(L_1−L_0)≥0. If H=0, one still must check the second gain: its expression is D(2V_1−L_1), where the full row's light counts may or may not be supported. When D=0 this is zero. Otherwise t=h−1, which is treated explicitly below.

For H>0 we have t≥h. Put the three incremental light rates z_i=ΔF_i(t)/F_i(t) for the assigned widths i=q or q+1. Let A,B,C be respectively their normalized elementary means of degrees 1,2,3. By the same sampling formula with base 1, V_0/P_c(0)=A, L_0/P_c(0)=B, V_1/P_c(0)=A+B, L_1/P_c(0)=B+C. Newton gives B/A≤A and C/B≤B/A (zero rates via continuity), hence L_1/V_1≤B/A=L_0/V_0. We show
B/A≤2h/(3t+h)≤2D/(3H+D).
The right inequality follows from cloning at h, tD≥hH. For the left, deletion bounds each z_i from above by i/(t+1−i), and B/A=e_2(z)/e_1(z) increases in each z_i (the partial numerator is the sum of squares of the remaining terms plus their pair products). Since B/A is homogeneous of degree one, t times this upper estimate decreases weakly with t, whereas 2ht/(3t+h) increases. It therefore suffices to check at t=h against 1/2.

Let a=q/(h+1−q), a'= (q+1)/(h−q). For h≥3q+2 the mean A≤(3q+c)/(3(h−q))≤(h+1)/(3(h−q))≤1/2. For h=3q use c≤1, so the worst three rates are a,a,a'; 2e_2−e_1=2a(a−1)+a'(4a−1)=−(q+1)/(2q(2q+1)²)<0. For h=3q+1 use c≤2, so the worst rates are a,a',a'; 2e_2−e_1=a(4a'−1)+2a'(a'−1)=−q/[2(q+1)(2q+1)²]<0. This establishes both moving-heavy inequalities when H>0.

At t=h−1 all light widths are supported because h−1≥q+1 for q≥1. The deletion bound on all z_i is at most (q+1)/(h−1−q)≤2, the largest value occurring at q=1,h=3. Thus L_1/V_1≤B/A≤A≤2 and the remaining case D(2V_1−L_1) is nonnegative. This proves the stated seven-cell comparison.
