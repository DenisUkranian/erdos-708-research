# Direct coverings and quantitative comparison for Erdős 708

The [full asymptotic verification](../external_asymptotic_2026_12_04/) credits @begcdn's Lean proof of $g(n)=(2+o(1))n$ after combining its upper bound with the classical lower bound. The results here give a direct proof with an exact coefficient two under a source restriction, an alternative route through published occupancy estimates, and more quantitative consequences of the existing finite comparison.

| Result | Proof method and scope |
| --- | --- |
| [Exact level covers for at most four distinct prime factors](three-prime-factors.md) | Separate Hall matchings at each larger prime-power endpoint and a forest bound at shared target positions. This is an integral proof uniform in the interval shift. It also gives a budget for each fixed bound on the number of prime factors, with no restriction on exponents. |
| [Another route to the asymptotic via occupancy](occupancy-route.md) | Combine Chen Zhisui's positive-density argument with the project's audited vanishing-density chain. The intermediate occupancy inequality has a written and computational verification. The corresponding Lean theorem takes that inequality as a hypothesis. |
| [Analytic occupancy range](occupancy-analytic-range.md) | An elementary bound proves the needed occupancy inequality for $3/2\le\lambda\le17/10$, reducing the range that uses Chen’s numerical certificate. |
| [Adaptive quantitative transfer](adaptive-transfer.md) | The uniform hinge error is $O(M\exp(-c\sqrt{\log\log M}))$. An adaptive cutoff and a count of supported moduli give this bound using the existing finite certificate. The [elementary version](quantitative-transfer.md) gives $O(M/\log\log M)$ using only the second moment. |
| [Sharpness for compatible moments](moment-sharpness.md) | Feasible rank two already forces the factor two in this abstract comparison, even with factorized moments and reciprocal marginals from a genuine prime band. The target law is a synthetic distribution. |
| [Synthetic interval obstruction](synthetic-interval-obstruction.md) | Exact floor counts at every compatible product and at most one multiple above the length still permit a synthetic covering optimum of $2n-o(M)$ at small fixed positive densities. |

The exact covering proof and the occupancy argument use no half-sampling certificate. In the quantitative transfer that certificate is the only input from the external dense proof. The exact all-$n$ upper bound for unrestricted sources remains open.

The [Lean formalization and replay](../formalization_2026_12_04/) give the precise scope of the checked Hall and interval arguments, occupancy estimates, adaptive budgets, and moment obstruction.
