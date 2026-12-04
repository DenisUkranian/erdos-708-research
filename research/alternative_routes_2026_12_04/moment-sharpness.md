# The factor two is sharp for compatible inclusion moments

A set of labels is feasible when its total cost is at most one. An inclusion moment indexed by a feasible set `S` is the probability that the sampled set contains `S`. The comparison $\mathbb E(W(X)-2d)_+\le \mathbb E(W(Y)-d)_+$ from the [two-threshold certificate](../external_asymptotic_2026_12_04/dense-certificate.md) assumes that $X$ is feasible and that the two laws agree on feasible inclusion moments. Under these hypotheses the factor two cannot be decreased, even when every feasible moment factors into singleton marginals and the feasible sets have rank two.

## Two laws with the same moments

Assume all pairs are feasible and no triple is feasible. Give every label price $d$, with $0<d\le1$, so a set $B$ has load $W(B)=d|B|$. Choose positive marginals $r_i$ with $\lambda=\sum_i r_i\le1$ and $\delta=\max_i r_i$. Write $e_2=\sum_{i<j}r_i r_j$.

The source law $X$ assigns mass $r_i r_j$ to the pair $\{i,j\}$, mass $r_i(1-\lambda+r_i)$ to singleton $\{i\}$, and mass $1-\lambda+e_2$ to the empty set. These masses are nonnegative and sum to one. Every singleton marginal is $r_i$ and every pair moment is $r_i r_j$.

For $Y$, use the clustered law from the earlier [two-heavy slack obstruction](../asymptotic_continuation_2026_12_02/PairSlackObstruction.md). With probability $\delta^2$, include each label independently with probability $r_i/\delta$. Otherwise put unconditional mass $r_i(1-\delta)$ on each singleton and put the remaining mass $1-\delta^2-\lambda(1-\delta)$ on the empty set. This remainder is nonnegative. The singleton moments are $\delta r_i+r_i(1-\delta)=r_i$, and the pair moments are $\delta^2(r_i/\delta)(r_j/\delta)=r_i r_j$. Thus all feasible moments agree exactly.

Only the clustered part of $Y$ contributes excess above $d$. Its expected number of labels conditional on being in that part is $\lambda/\delta$. For $0<\varepsilon\le1$, the source excess above $(2-\varepsilon)d$ comes entirely from pairs. Consequently,
$$
 \mathbb E(W(Y)-d)_+\le d\delta\lambda,
 \qquad
 \mathbb E(W(X)-(2-\varepsilon)d)_+=\varepsilon d e_2.
$$
For $N$ labels of cost $1/2$ take $r_i=1/N$. Then $\lambda=1$, $\delta=1/N$, and $e_2=(N-1)/(2N)$. The desired strengthened comparison fails for $N>1+2/\varepsilon$. In particular, a polynomial supported on feasible monomials cannot lie above the strengthened source hinge and below the target hinge, since its expectations would agree under the two laws.

## Prime costs and reciprocal marginals

For fixed $1/3<a<b<1/2$, take the labels to be the primes in $(M^a,M^b]$, with costs $\log p/\log M$ and marginals $r_p=1/p$. Every pair is feasible and every triple is infeasible. Mertens' theorem gives $\lambda\to\log(b/a)\in(0,1)$, while $\delta\to0$ and $e_2\to\tfrac12\log^2(b/a)$. The two exact abstract laws above have these costs and marginals. The source excess stays positive and the target excess tends to zero.

For comparison, the actual canonical interval $[1,M]$ has a distribution on these sets of prime divisors that is asymptotically close to the abstract source law. Its singleton and pair moments differ from their reciprocal products by at most $1/M$ each. Since no canonical row contains three distinct labels, the probability of each pair is its pair moment. Singleton atom probabilities follow by subtracting the incident pair moments. The sum of the absolute differences of all atom probabilities is $O(|P|^2/M)=o(1)$, where $P$ is the chosen prime set. The clustered target law is a probability model with the required moments. Its realization by a consecutive-integer interval is a separate question. Thus any improvement based on these prime bands needs interval information beyond the feasible inclusion moments.

The displayed identities and inequalities give a written proof. The argument uses no finite numerical search.
