# Correction to the probability-gap calculation

M2's independent review identified an erroneous strengthening written in the frozen tp-all.md. In the paragraph bounding P_(v+1)−P_v, the second denominator factor relative to e_v obeys
1+e_(v+1)/e_v ≤ 1+ρ(d−1−v)/(v+1) ≤ ρd/(v+1).
The last numerator is d, as (v+1)+(d−1−v)=d. The first factor is ≤d/(d−v). The Newton numerator divided by e_v² is ≥d/[(v+1)(d−v)]. Their quotient therefore gives P_(v+1)−P_v≥1/(dρ), including both endpoints. The stronger intermediate expression 1/[ρ(d−v)] in the frozen version is false. Every subsequent estimate in that proof uses only 1/(dρ), so the stated theorem, calculation domains, and computation results are unchanged. This addendum supersedes those two sentences only.
