# Five occupied grandchildren on two adjacent capacity levels

For k=3p+b, p≥3 and 0≤b<3, suppose every grandchild in the ternary cyclic scatter has capacity t or t+1. The five-occupied-cell count cannot decrease under transposition, conditional on the usual lower-width extremal hypotheses for the cloning and deletion bounds. This includes nonconstant rows and mixed targets.

Fix one target child h that splits and label the other two widths P,Q. All belong to {p,p+1}. Let l_i, i=1,2,3, be the even ternary branch sizes of h. The case t+1<p has zero old count. If t≥p−1, all light profiles c_i=F_{l_i} are positive at t since l_i≤ceil((p+1)/3)≤p−1. Define λ_i=c_i(t+1)/c_i(t)−1, e_i the elementary symmetric functions of the three λ, u_i=λ_i/(1+λ_i), E_i the elementary symmetric functions of the u, and a=E_1. A split row with r highs has light weight proportional to

    D_r=1+r e_1/3+binomial(r,2)e_2/3+binomial(r,3)e_3.

Indeed a uniform permutation of the three assigned widths places any given one, two, or three of their positions in the high cells with probabilities r/3, binomial(r,2)/3, or binomial(r,3). For a heavy target P the row sum is 3F_P(t)+r ΔF_P(t). When F_P(t)>0, normalization gives H_r=1+(j/3)r where j=ΔF_P(t)/F_P(t). The two heavy factors can have different j.

Before transposing let r_1,r_2,r_3 be the high counts per row; after transposing the high counts in the columns form their balanced integer repartition. This follows because the high positions cycle among the columns, with a full row of highs contributing a common one. For this fixed split width the score is, up to a fixed positive multiplicity, Σ_{i,j,l distinct} D_{r_i}H_{r_j}J_{r_l}. A unit transfer from largest x to smallest s at x−s≥2 is among (s,x)=(0,2),(1,3),(0,3). Group terms by the function assigned to the unchanged coordinate. For two linear heavy factors the symmetrized product gain is nonnegative. For D against a linear H, the changes in the two terms of D_s H_x + D_x H_s have the following values:

| (s,x) | gain in D_s+D_x | gain in x D_s+s D_x |
|---|---|---|
| (0,2) | −e_2/3 | 2e_1/3 |
| (1,3) | −e_2/3−e_3 | 2e_1/3+e_2/3−e_3 |
| (0,3) | −2e_2/3−e_3 | 4e_1/3+e_2/3 |

The gain is the first column plus (j/3) times the second column. The final line is the sum of the first two with an additional nonnegative e_3 in the second column.

If F_P(t)>0, then t≥p. Deletion gives u_i≤l_i/(t+1)≤1/2 and a≤(p+1)/(t+1)≤1. Cloning gives j≥p/t≥a/(2−a); at a=(p+1)/(t+1) the last inequality reduces to (p−1)(t−p)≥0. For (1,3), clearing the positive denominator ∏(1−u_i) turns the required inequality into j(2a−3E_2)≥3E_2. Since 3E_2≤a² and a≤1, the bound on j proves it. For (0,2), e_2/e_1≤a/(3−a) when a>0. To check this, clear the same denominator and get

    a²−(3+a)E_2+9E_3 = Σ_cyclic (1/2−u_i)(u_j−u_l)^2 >= 0.

Since (3/2)a/(3−a)≤a/(2−a), we have 2j e_1≥3 e_2 as needed. At a=0 both gains vanish.

If F_P(t)=0, the heavy row weight is r times a nonnegative constant. Only the second numeric column of the table is needed. For (1,3) it has the sign of 2a−3E_2, which is nonnegative because a≤(p+1)/(t+1)≤(p+1)/p<2. The other two entries are visibly nonnegative. This includes the boundary t=p−1. Apply the argument for P and Q in turn, establish nonnegative changes for the whole score, and iterate to the balanced high-count vector. Summing over the choices of h completes the conditional theorem.

This argument is for scatter on just two adjacent capacity levels; the individual grandchild values may be distributed unevenly in the initial rows. The input claim concerns five occupied cells and neither proves the seven-cell comparison nor deals with an arbitrary number of levels.
