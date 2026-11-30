# Five cells with two identical constant minimum rows

Fix k=3p+b as in the other five-cell notes. Suppose the initial branch capacities are (3t,3t,x), x≥3t, so that the first two rows are (t,t,t) and the third has capacities u_1,u_2,u_3≥t. The five-cell bucket cannot decrease whenever

    4 (p+1−ceil((p+1)/3))^3 >= (p+1)^3.                         (1)

This includes all p≥18, since p+1−ceil((p+1)/3)≥2p/3 and 32/27>(19/18)^3. The result assumes the smaller-width finite extremal hypotheses, so their cloning and deletion inequalities apply. The proof below actually permits any u_j≥t, without requiring a balanced third row.

First, if t<p then both minimum rows have no heavy cell, and the old count is zero. Otherwise, for each light branch width l≤ceil((p+1)/3), any heavy width P∈{p,p+1} and any a≥t with F_P(a)>0, we have

    F_P(a+1)/F_P(a) >= (F_l(a+1)/F_l(a))^(3/2).                (2)

Indeed the left ratio is at least 1+p/a by cloning. The inner ratio on the right is at most (a+1)/(a+1−l) by deletion. For v=p/a∈[0,1] consider the concave function (1+v)^(2/3) (1−(l−1)v/p), whose concavity follows by differentiating twice. Its value at 0 is 1 and (1) says its value at 1 is at least 1+1/p. Interpolating proves (2). Multiply ratios along the interval to each u_j.

Fix the width h of the split child, let its light widths be l_1,l_2,l_3, and label the two heavy widths P,Q. Normalize light counts by their values at t. For the grandchild u_j write w_{ij}=F_{l_i}(u_j)/F_{l_i}(t)−1, a_j=(Σ_i w_{ij})/3, and M_j=max_i w_{ij}. Write H_j=1+z_j=F_P(u_j)/F_P(t) and J_j=1+y_j=F_Q(u_j)/F_Q(t). For now take both denominators positive. By (2) we have z_j,y_j ≥ (1+M_j)^(3/2)−1 ≥ (3/2)M_j.

Average uniformly over the six light permutations, retaining the common positive factor for allowed assignments. When a new column with third-row entry u_j splits, its light weight is 1+a_j. Its heavy row sums are 2+H_j and 2+J_j. For the old third row the light weight is

    L=1+Σ_j a_j+Σ_{j<k} B_jk+T,

where B_jk is the mean w_{i,j}w_{i',k} over distinct ordered light labels and T is the mean ∏_j w_{π(j),j} over permutations. Consequently B_jk≤min(a_j M_k,a_k M_j), and T≤a_i M_j M_l whenever i,j,l are distinct. In the old orientation the normalized total is 6Σ(H+J)+18L. In the new orientation it is Σ_{i,j,l distinct} (1+a_i)(2+H_j)(2+J_l).

After cancelling constants and first-degree terms, the required comparison is

    3 Σ_{i≠j} a_i(z_j+y_j) + Σ_{i,j,l distinct} z_j y_l (1+a_i)
      >= 18 Σ_{j<l} B_jl + 18 T.

For an unordered pair i,j, the first sum contributes at least 9(a_i M_j+a_j M_i)≥18B_ij. Each of the six terms a_i z_j y_l is ≥(9/4)T. If M_i≤1 for some i, then T≤M_j M_l for the other two indices. The two constant-in-a terms z_j y_l+z_l y_j pay another (9/2)T, taking the total to 18T. If instead every M_i≥1, convexity gives ((1+M_i)^(3/2)−1)/M_i ≥ 2^(3/2)−1 ≥ sqrt(3). Each a_i z_j y_l is then at least 3T, again sufficient.

If F_P(t)=0, the same inequality follows by taking a limit: at the finitely many used capacities v≥t replace F_P(v) by F_P(v)+ε(1+M(v))^(3/2), where M(t)=0 and M(u_j)=M_j. Its ratios relative to t obey the same lower bound. Remove the added term by continuity of the unnormalized scores; similarly for Q. Summing over choices of h gives the claimed comparison. No relative ordering between the distinct light profiles is needed.
