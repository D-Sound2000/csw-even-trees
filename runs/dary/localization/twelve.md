# Linear tail at twelve times the child width

Use the least-target ternary hypotheses of linear.md. For p≥48 the forbidden comparable region already begins at s≥12p. Thus a least failure with p≥48 has a witness with n<39p(p+1)/(p−1/2). The proof here uses conditional TP2 (M2 accepted the corrected version). Finite optimality in the remaining window is open.

Let P,u,A,B be the terminal scale, width, and capacity endpoints of linear.md. Here P≥3, A≥12u≥192. The actual far constant is R=(p+1)/(p−1/2)=1+1.5/(p−1/2); write tau=1.5/(p−1/2)≤3/95. Hence B−A≤tau(A+1)+(1+tau)(u+1)+2. This gives
$$
 (B−A)/A ≤ (3/95)(1+1/192)+(98/95)(17/192)+2/192 <0.134.
$$
The terminal logarithmic ratio step is ≤(1.01/A)(1+u²/A), by the exact two-sided quotient and u/A≤1/12. Therefore its logarithmic spread is <0.134(1.01)(1+47/12)<0.666; the total with the attenuation terms is <0.667. In particular the projective width ratio spread on [s,x] is ≤rho=1.98: use exp(0.667)<1.98, for example the first four Taylor terms with the tail bounded by (0.667)^4/[24(1−0.667/5)]. The far bound gives x/s≤1+tau+(1+tau)/12<1.12. Thus every local sibling capacity a≤ceil(x/3)≤s/2.

Choose h,g so the target uses two h's, one g. Let r=g/h and B_t=r_m+r_s+r_(x−1)−r_t−r_(t+1), as in theorem.md. If r increases (ordinary orientation), B_t≥2r_s−r_x≥(2−rho)r_s≥(2−rho)r_m/rho. If r decreases (reverse orientation), B_t≥2r_x−r_s≥(2−rho)r_x≥(2−rho)r_m/rho. Monotonicity follows from corrected TP2. Consequently positive coefficients in the t-summand reduce by at most a factor rho/(2−rho)=99, even at a hostile middle capacity.

Both h(m) and g(m) dominate their value at a by at least 2^p through leaf-doubling. The remaining two-factor multiplier h(s)h(x−1)/(h(t)h(t+1))≥exp(−4.2−4.2p²/s), as proved in theorem.md from x−s≤2s/p+2p. At s≥12p and p≥48,
$$2^p≥99\exp(4.2+4.2p/12),$$
since log 2>2/3 and log 99<5. Thus the K_mix and K_h coefficients both dominate their required local multiplier as in all-arity.md. This proves the large-s transfers and the claimed localization. The child width p<48 is already covered by linear.md or the smaller fixed-column cutoffs.
