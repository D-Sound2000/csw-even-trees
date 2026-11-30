# Computable fixed-column cutoffs for the even-child comparison

Derived by independent branch I2 on 30 November 2026 after auditing the coordinator's qualitative eventual-comparison theorem. Assumptions and domain are those of Conjecture 1.1 in the archived paper. The construction below needs no unknown oracle and may yield a very large cutoff. No specific numerical cutoff is claimed here.

**Theorem.** For integers d≥3 and k>d there is a uniform terminating algorithm, taking d,k as input, returning an integer N such that for every n≥N each padded d-tuple of even branch hosts with n leaves has score at most F_k(n)=c(E_k,E_n). Consequently one can decide the simultaneous all-host assertion for every target j≤K at fixed d,K: check finitely many root vectors in ascending target and host order. This assertion about a family is false as soon as one of the tested root inequalities fails, since that vector itself is a host; if all pass, the host induction is valid. This does not decide the unrestricted conjecture over unbounded d,K, nor claim an isolated column is decidable by this argument if a prerequisite column fails.

Write U_j=ΔF_j, W_j=Δ²F_j. Use a_j,L_j,H and M as in the R2 candidate, section on eventual comparison. All are explicitly computable rationals, and M>0 for k>d. We give rational upper bounds for the asymptotic errors that are effective through the second difference.

## 1. Balanced tables with a one-power error

For every j≥2 one can compute nonnegative rational constants C_j,D_j,G_j satisfying for every integer n≥1

    |F_j(n)−a_j n^j| ≤ C_j(n+1)^(j−1),
    |U_j(n)−j a_j n^(j−1)| ≤ D_j(n+1)^(j−2),
    W_j(n) ≤ L_j a_j n^(j−2)+G_j(n+1)^(j−3)    (j≥3).

For j=2, F_2=n(n−1)/2, U_2=n, W_2=1=L_2 a_2. Use F_0=1 and F_1=n, with U_0=0, U_1=1, W_0=W_1=0. All estimates that also have a zero argument extend by increasing their constants to cover the single exact value at 0. This extension uses the exact conventions on constants and zero functions for widths 0 and 1.

Here are details of a rational-operations algorithm for the constants. Process j in increasing order. Write n=dq+r and the balanced child arguments v=q or q+1. The exact recurrences for the three rows use one summand per distinct assignment of target widths i equal to floor(j/d) or ceil(j/d); widths zero have constant factor 1. For F_j the within part is a sum of d copies F_j(v). For U_j that part is U_j(q); each crossing product differentiates one designated slot via U_i(q). For W_j there are no within terms off a carry, and two designated slot factors change to first differences. At r=d−1 the sole within term is W_j(q), and the crossing sum replaces one factor by W_i(q). These identities hold from n≥2, and all earlier values can simply be tabulated from the base trees.

To bound residuals in a crossing product with known error envelopes, replace each factor by its leading polynomial in q or q+1. An absolute error bound for the product is the difference between the product of the absolute leading polynomials plus their individual error bounds and the product of the absolute leading polynomials. For an upper bound on terms containing W_i, all factors are nonnegative; directly substitute the positive upper envelopes and subtract the product of their leading terms. A factor identically zero contributes nothing. Replacing q+1 by q in a leading term changes it by a lower-degree polynomial. Bounding a polynomial of degree ≤h in absolute value by its coefficient one-norm times (q+1)^h makes every residual constant effective. All binomial coefficients, polynomials and finitely many residue classes here are computable. The inherited error in the *same* row is kept separate in the following estimates.

For F_j, at j≥3 the leading q^j coefficient from the within and crossing parts is d a_j+H=a_j d^j, so the residual is at most B(n+1)^(j−1) for a computed B. The inherited error is at most C_j Σ(v+1)^(j−1). The ratio of the latter sum without C_j to (n+1)^(j−1) tends to d^(2−j)<1. To produce an explicit threshold, choose rational d^(2−j)<h<1. For each residue the polynomial h(dq+r+1)^(j−1)−Σ(v+1)^(j−1) has positive leading coefficient. If its lower coefficients have absolute sum S and leading coefficient b>0, every q≥1+ceil(S/b) gives a nonnegative value. Taking all residues supplies a computable q0. Now C_j≥B/(1−h), increased to bound all finitely many n below the threshold by direct tabulation, closes the induction.

For U_j, the leading q^(j−1) coefficient is j a_j+H j/d=j a_j d^(j−1), by symmetry over the marked slot. Its residual is at most B'(n+1)^(j−2). The sole inherited error is D_j(q+1)^(j−2). For j≥3 its normalized coefficient tends to d^(2−j)<1; use the same polynomial-threshold procedure and base table as above.

For W_3, the target is a star when d≥3. The two-slot mixed difference off a carry is the sum of the remaining d−2 balanced child sizes, and on a carry W_3(n)=W_3(q). Thus W_3(n)≤(d−2)ceil(n/d) by induction. Its slope (d−2)/d equals L_3 a_3 from the mixed coefficient (including d=3), so G_3=d−2 works.

For j≥4 the off-carry leading coefficient in n is exactly L_j a_j. For a carry the coefficient, including the leading term of W_j(q), is ≤L_j a_j by the R2 carry inequality. Thus in a carry the leading difference is nonpositive and may be dropped when constructing the *upper* error polynomial; all remaining expressions have degree ≤j−3. Each child width i≥3 has an already-computed W_i upper error of degree i−3, and widths ≤2 are exact. Only G_j(q+1)^(j−3) is inherited. Its ratio to G_j(n+1)^(j−3) tends to d^(3−j)<1, giving G_j by the same finite polynomial-threshold argument. This completes all inductions without any unknown limiting convergence time.

## 2. An effective neighborhood of the center

Write m=n/d, let s and x be smallest and largest parts with x≥s+2, and let t run from s to x−2. The transfer gain is the sum of the R2 two-slot kernel over t. Construct the following rational polynomial in d real variables u=t/m, v=s/m, and the other d−2 normalized branch sizes w_l. For each distinct width assignment (i,h,i_3,...,i_d), with i assigned to the t slot and h to the s slot, include

    (∏ a_width) [ih u^(i−1) v^(h−1) − L_i u^(i−2) v^h] ∏_{l≥3} w_l^i_l .

The term involving L_i is zero when i=1 and is omitted before forming exponents. Add −a_k L_k u^(k−2) for the within-branch loss. Call the resulting polynomial Q. At the all-ones vector its value is H M>0, by the audited margin. Simple interval arithmetic on successively halved rational boxes [1−ρ,1+ρ]^d must find 0<ρ≤1/2 and a rational g>0 certifying Q≥g on the box, by continuity and the strictly positive central value.

For the true unnormalized kernel, section 1 gives a lower bound m^(k−2) Q−B_1 m^(k−3) whenever m≥1 and all arguments are at most 2m. A computable rational B_1 follows by the same product expansion, using (2m+1)^e≤3^e m^e. For the negative terms use upper envelopes including W_i; for the positive term use absolute errors on U_i,F_i. Every affected factor loses at least one power, so the total error degree is at most k−3. Widths zero do not occur at k>d. For m> B_1/g the kernel is strictly positive on the chosen box. If every normalized branch lies there, every intermediate t/m also lies there. Hence a nonbalanced split in this neighborhood has a strict improvement. The balanced split itself gives equality.

## 3. An effective neighborhood of the vertices

Let x be the largest part and y=n−x, and z=ceil(k/d). For 0<y≤x the simple subset bounds F_j(t)≤t^j show that the crossing sum is at most A x^z y^(k−z), with A the number of distinct width assignments. If a smaller width is assigned to x, shifting a power from y to x gives this bound since x≥y. By section 1 one can compute X ensuring U_k(x)≥(k a_k/2)x^(k−1) for x≥X, e.g. by comparing D_k 2^(k−2)/x with k a_k/2. Choose rational 0<θ≤1 with A θ^(k−z−1)≤k a_k/2, by halving; k−z−1>0. Then 0<y≤θx implies the crossing term is ≤y U_k(x). The unconditional superadditivity and increment inequality give a total score ≤F_k(n). The singleton has y=0 and gives a tie. In this region x≥n/d, so n≥d X suffices.

## 4. A certified gap on the remaining simplex and the cutoff

On the simplex normalized by n (write c_l=v_l/n now), define the polynomial

    D(c) = a_k(1−Σ c_l^k) − Σ_assign (∏ a_width) ∏ c_l^width_l .

Outside the box in section 2 and the vertex neighborhoods in section 3 the closed set to consider is

    Σc_l=1,  c_l≥0,  max_l |d c_l−1|≥ρ,  c_l≤1/(1+θ) for every l.

If empty the middle check is vacuous. Otherwise D is strictly positive everywhere on this compact set by the strict Muirhead/boundary argument in the R2 review. There is a simple rational method to produce its positive minimum *lower bound*, rather than relying on a nonconstructive choice of minimum. Subdivide [0,1]^d into closed dyadic boxes. Discard boxes certified disjoint by the displayed linear restrictions: split the maximum condition into 2d choices of one coordinate and sign, intersect the coordinate intervals with the resulting half spaces, and test if the sums of lower and upper endpoints bracket 1. This determines feasibility exactly. Evaluate D by rational interval arithmetic on each surviving box. Refine until the lower endpoints are all positive and return their minimum g_2; when all boxes were discarded skip this region. Termination follows because interval widths for a fixed polynomial tend uniformly to zero with box diameter and each surviving box meets the compact set.

Uniformly in all integer split sizes 0≤v_l≤n, the true difference F_k(n) minus the full score differs from n^k D(c) by at most B_2 n^(k−1). Compute B_2 from section 1 by the product expansion with v_l+1≤2n, adding the errors of the d within terms and the host itself. Thus n>B_2/g_2 bounds every split in the middle region. Return any integer strictly larger than d, d B_1/g, dX, and (if the region exists) B_2/g_2. If a split exceeds F_k(n), pick a maximizing split for that n. It can lie in neither the middle nor the vertex region, and a strict improvement in the center region contradicts maximality. This proves the algorithm's output claim.

For a bounded range of target columns combine the cutoff above with the universal star theorem and the balanced-child recurrence. If a sub-threshold counterexample is found the root tree assembled from its even children witnesses the failure. If no test fails, induction on host size applies to within terms and induction on target to the branch factors of crossing terms. Only the original internal arities 2 through d are needed; zero padding covers them all.
