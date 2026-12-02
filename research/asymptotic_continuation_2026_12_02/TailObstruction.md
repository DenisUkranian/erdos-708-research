# Matched admissible moments do not imply the shifted tail comparison

Let labels have additive costs in \((0,1]\), and call a mask admissible if its total cost is at most 1. Let \(\mu\) be supported on admissible masks, and let \(\nu\) have the same probabilities of containing each admissible mask. Even with unit prices, one can have
\[
 \Pr_{\mu}(Y>d+1)>\Pr_{\nu}(Y>d)
\]
for every \(0\le d<1\).

Take three label classes of sizes \(6,5,1\), with costs \(17/100,21/100,82/100\) respectively. Conditionally on the three counts, choose a uniform subset independently within each class. Assign the following integer masses to the counts, and divide both laws by 205.

| \(\mu\) counts | mass | \(\nu\) counts | mass |
| --- | ---: | --- | ---: |
| (0,2,0) | 30 | (0,0,0) | 2 |
| (0,4,0) | 15 | (0,1,1) | 15 |
| (1,0,1) | 30 | (0,3,0) | 30 |
| (3,0,0) | 100 | (0,5,0) | 3 |
| (5,0,0) | 30 | (2,0,0) | 60 |
| | | (2,0,1) | 15 |
| | | (4,0,0) | 75 |
| | | (6,0,0) | 5 |

All \(\mu\) costs are at most \(99/100\). The proper submasks of each of the count rows \(a=(6,0,0), b=(0,5,0), c=(0,1,1), e=(2,0,1)\) are admissible, and each of these four rows is inadmissible. For a row \(v\), define the signed law with integer masses
\[
 T_v=\sum_{u\le v}(-1)^{|v|-|u|}\prod_i\binom{v_i}{u_i}\,\delta_u.
\]
For a count vector \(k\), the unnormalized moment of \(T_v\) at \(k\) is \(\prod_i\binom{v_i}{k_i}\) if \(v=k\) and zero otherwise. Indeed, the product of the binomials in the summand factors by
\(\binom{v_i}{u_i}\binom{u_i}{k_i}=\binom{v_i}{k_i}\binom{v_i-k_i}{u_i-k_i}\), and the remaining alternating binomial sums cancel unless all \(v_i=k_i\). The difference of the displayed integer laws is \(205(\nu-\mu)=5T_a+3T_b+15T_c+15T_e\). Its admissible moments vanish. Dividing each binomial moment by the product of the corresponding class binomial coefficients gives the probability of each fixed subset inclusion.

The source has at least two labels surely, whereas the target is empty with probability \(2/205\). The shifted tail gap is therefore exactly \(2/205\) on the stated range. A shared deterministic unit-price label of cost \(1/100\) gives the same gap for \(1\le d<2\). The legal source rows remain legal, and every new feasible moment containing this label reduces to an old feasible moment. Alternatively, rescale all original costs by \(1/2\) and add a common deterministic unit-price label of cost \(1/2\). Conditioning on that largest label produces the original budget and the same failure for the largest-label hinge increment at threshold 1.

Lean 4.30.0 verifies all finite admissible moment equalities and both numerical tail values in TailObstruction.lean with no axioms. The ordinary thresholds-two-and-one hinge comparison holds in this example, with \(220/205<427/205\). Its moments do not factorize as \(\prod_i r_i\), so the example leaves arithmetic tail estimates with additional hypotheses open.
