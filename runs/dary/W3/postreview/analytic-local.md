# Supplement to the unrestricted proof

The frozen proof at `0c0cff874213ae32c5f6d827b18b3248b24bf991` uses finite seed comparisons in the local shape of the counting sequence. This supplement gives an analytic induction to replace those comparisons for every arity d ≥ 3. The accepted unrestricted proof and its three verdicts are preserved in the [research archive](https://chatgpt.com/library?file_id=libfile_fde3_f-19948f24c268819188f819b7f325d934_ec5bb7db2284819184b33bcfb6c55c4c&account_id=personal).

## Statement and dependencies

Fix d ≥ 3. Write Fᵤ(m) for the count of u-leaf even patterns in the m-leaf even host, with F₀(m)=1. For a least failing target width k in the source conjecture use only 1 ≤ j with j+1 < k. Equivalently, when deriving the local estimates for one such pair, assume extremality through j+1. Cloning in this argument requires this scope. All polynomial comparisons below are coefficientwise. Use Yⱼ(m,z)=Fⱼ(m)+z Fⱼ₊₁(m) and Gⱼ(m,z)=Σ₀≤ᵦ≤d F_{dj+b}(m) zᵇ, with the endpoint b=d interpreted using d large child widths.

For a sequence U write Kᵤ(m)=U(m)²−U(m−1)U(m+1) and Wᵤ(m−1)=U(m+1)−2U(m)+U(m−1). In a step with m=dq+r, Mᵧ(m) is the product over the d−2 static slots. For r>0 there are r−1 slots at q+1 and d−1−r at q. For r=0 all are evaluated at q. For m≥1 the two local conclusions are Kᵧ(m)≥0 and Mᵧ(m)Kᵧ(m)≥W_G(m−1). At d=2 only the base pair j=1 is asserted here.

The inherited inputs are the balanced even-on-even recurrence and its first and second differences, support, convexity and scalar log concavity at smaller widths, clone and deletion comparisons under predecessor extremality, the star second-difference ceiling, the crossing-only determinant inequality for adjacent coefficients, and the uniform crossing estimate Z≥d!A. They are used in the local argument before the outer root-partition comparison. When q=0 apply the single-level binomial formula with zero outside support. This supplement does not replace the separate outer comparison lemmas.

## Base pair

For j=1, Y(m)=m+choose(m,2)z and Kᵧ(m)=1+(m−1)z+choose(m,2)z². If r>0, m≥2q+1 gives Kᵧ(m)≥(1+qz)². Differencing the recurrence gives W_G(m−1)=Mᵧ(m)(1+qz)². At r=0, W_G(m−1)=W_G(q−1)+zY(q)^(d−1) and Kᵧ(dq)≥Kᵧ(q)+zY(q). Combine the smaller-host local inequality with Mᵧ(q)≤Y(q)^(d−2). The m=1 case follows directly from the same binomial identities.

## Noncarry

When r>0, the step to m+1 creates h=r+1 high slots, with 2≤h≤d. For an ordered pair u,v in {j,j+1}, weight each crossing by its count. In the updated crossing distribution let e be the expected target width in the changed high slot. Removing one of its q+1 leaves and applying deletion bounds the relative signed difference (R−1)/(R+1) by e/[2(q+1)−e], where R is the updated crossing divided by the previous crossing. Equivalently, one may clear denominators in the nonzero case; zero previous crossing uses the endpoint inequality separately. The clone bound for the within term needs e(dq+hu)≤2u(q+1) at q≥u. At q=u−1 its endpoint needs only he≤2u. For q<u−1 the within term of width u vanishes at both adjacent capacities. The crossing-only minors come from the unchanged sibling product.

For 2≤j<d, crossing width v is a v-element subset of the d slots weighted by q or q+1. Let πH and πL be one high or low slot's inclusion probability. Swapping one marked low with one unmarked high gives πH−πL≤πL/q. Thus πH≤v(q+1)/(dq+h), also by symmetry when h=d. Here e=πH. For q≥u, the sufficient scalar inequality follows from v≤u+1 and 2u(dq+h)−(u+1)(dq+hu)=(u−1)(dq−hu)≥0. For q=u−1 use hπH≤v≤2u.

For j=dp+b, p≥1 and 0≤b<d, write v=dp+c with c=b or b+1; c=d is allowed. The h high slots can jointly use at most c larger widths. Hence e≤p+min(1,c/h). It follows that (d+h)e≤2(dp+c)≤2(u+1): for c≤h the slack in the first inequality is (d−h)(p−c/h), and for c≥h it is at least (d−h)(p−1). Since he≥2 this implies de≤2u. For q≥u, subtract e(dq+hu) from 2u(q+1) and split the result into (q−u)(2u−de)+u[2(u+1)−(d+h)e]. For q=u−1 use he≤hp+c≤v≤2u. The argument works through both target residue boundaries. It removes the adjacent-width ratio assumption from this particular noncarry estimate.

## Carry for star pairs

At m=dq let Zᵤ=choose(d,u)qᵘ be the crossing center, cᵤ=choose(d−1,u−1)q^(u−1) its increment in either direction, Aᵤ=Fᵤ(q), Bᵤ,+=Fᵤ(q+1)−Fᵤ(q), and wᵥ=W_{Fᵥ}(q−1). The star curvature ceiling gives 0≤wᵥ≤choose(d−2,v−2)ceil((q−1)/d)^(v−2), using the direct w₂=1 boundary. From 2ceil((q−1)/d)≤q and 2^(v−2)≥v−1 one gets cᵥ≥(d−1)q wᵥ. The identities dq cᵤ=uZᵤ and q Bᵤ,+≥uAᵤ now give cᵤcᵥ≥Zᵤwᵥ and Bᵤ,+cᵥ≥(d+1)Aᵤwᵥ, since u(d−1)≥d+1. This pays the curvature cost for each ordered pair, including d=3,u=2. When q=1 use w₂=1 and wᵥ=0 for v≥3.

## Carry for larger widths

At m=dq write A=Yⱼ(q), B₋=A−Yⱼ(q−1), B₊=Yⱼ(q+1)−A. Let Z be the crossing center and D₋,D₊ its signed one-slot increments, both taken in the increasing direction. Thus W_A=B₊−B₋ and W_C=D₊−D₋. The center is dA+Z; its backward and forward increments are B₋+D₋ and B₊+D₊. Expanding its determinant gives K_Y=K_C−Z W_A+B₋B₊−dA W_A+B₋D₊+B₊D₋−dA W_C.

For positive supports tilt slot weights d−c and c by the normalized forward increments of Fₚ(q) and Fₚ₊₁(q). For q≥u clone gives the lower bounds a₋=u/(q+u−1), a₊=u/q on the two normalized within increments. Scalar log concavity together with deletion gives δₗ,−≥[1−l/(q+1)]δₗ,+ for each child width l. The scalar sufficient condition is that the tilted mean child width be at most H(q)=u(q+1)(2q+u−1)/[(dq+u)(q+u−1)]. H is nondecreasing for q≥u. A zero within center pays no mixed within-curvature cost. The argument can be written homogeneously at zero crossing weights.

For d=3 the ratio of upper to lower normalized increments is ≤3. The mean is ≤p+3c/(3+2c). H(q)≥3(3p+c)/8 suffices for all c=0,1,2,3 except p=c=1. In that case H(q)≥H(u)≥8/5 at u≥3; clearing the last inequality gives 3(5u−3)(u−3)≥0. For d≥4 the corresponding ratio is ≤8/3. Write t=c/d. The mean is ≤p+8t/(3+5t); H(q)≥3(dp+c)/[2(d+1)]≥6(p+t)/5. The comparison reduces, at its smallest p=1, to 30t²−17t+3>0, whose discriminant is −71. Thus B₋D₊+B₊D₋≥dA W_C in every case.

Let X=Yₚ, and let T take the adjacent coefficients b,b+1. The crossing determinant bounds K_C below by ((d−1)/d) Z T(X^(d−2)K_X). The smaller-width local inequality and sibling amplification give K_C≥(Z+(d+1)A)W_A. In d≥4 each static slot is at most half the center capacity and cloning (or superadditivity) gives the factor 2^(d−2). Together with Z≥d!A, the numerical margin is (d−1)2^(d−2)/d≥3>1+(d+1)/d!. The factor for d=3 and p≥2 is six from three-way leaf dilation. For p=1,q≥3 use q≥(5/2)floor((q+1)/3) in the two explicit binomial coordinates, and (2/3)(5/2)=1+4/6. For q=2 use factor two and A=0; for q=1, W_A=0.

Consequently K_Y≥B₋B₊+A W_A. The smaller-host bound K_Y(q)≤B₋B₊ follows by subtracting A W_A. Apply the smaller-host local inequality and Y(q)^(d−2)≥2Mᵧ(q) for j≥2 at the positive-support carry; the zero-support branches follow by multiplication. This pays W_G(q−1)+Y(q)^(d−1)W_Y(q−1), precisely the balanced carry second difference. At each descent in target width p<j; the same-width descent q<m is a separate host induction.

## Review and attribution

A fresh AI reviewer independently reviewed the ternary simplification and the all-arity star replacement conditional on the explicit antecedents, checked 20,860 local invariants and 60,800 ordered restoration instances with exact arithmetic, and supplied the short d≥4 tilted-mean comparison. A separate worker checked 342,528 ordered star carry probes. These experiments test the formulas. The general conclusions use the inequalities above. No Lean compilation or human review of this supplement is recorded.

Dhruv Soundarapandian chose the research target, proposed root-partition reduction, commissioned and enabled the pipeline, and directed this window toward a uniform proof. The analytical base and ternary carry refinement came from the coordinating AI, the noncarry and star arguments from the carry worker, the ordered clone payment from the root worker, and the d≥4 algebraic compression from the independent reviewer. The antecedents, frozen unrestricted theorem, and all three original verdicts retain their own attribution.

[Exact certificate compression and its reproducible program](https://chatgpt.com/space/page_d1685c867f2c81918d2b05c6f0516295) · [Carry proof and formalization recovery notes](https://chatgpt.com/space/page_4ebb1ce22f888191b7526d338e0f44fc)
