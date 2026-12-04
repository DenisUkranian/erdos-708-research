# Covering the two largest primes can cost more than one position per source

Let $P$ denote the marked primes and $V_P(b)=\sum_{p\in P}v_p(b)$ their total valuation. In a two-stage method whose first stage covers only cofactors, the second stage can require more positions than the number of sources. This persists even if that stage can use every target position, pool demands arbitrarily and count full valuations.

**Theorem.** Fix $1/3<\alpha<\beta<1/2$ satisfying $3\beta<4\alpha$. There are $M\to\infty$, sets $A$ with $M=\max A$ and positive intervals $I$ of length $M$ such that
$$
n=|A|=\left(\frac{\lambda^2}{2}+o(1)\right)M,
\qquad \lambda=\log(\beta/\alpha),
$$
and every $B\subseteq I$ covering just the valuations of the two marked primes in each source has size
$$
 |B|\ge n+\left(\frac{\lambda^3}{6}-o(1)\right)M.
$$

Choose large $X$, take the full set $P$ of primes in $(X^\alpha,X^\beta]$, and choose two distinct $p_0,q_0\in P$. Set $M=p_0q_0\lceil X/(p_0q_0)\rceil\sim X$ and take for $A$ all $a\le M$ divisible by two distinct primes from $P$. By $3\alpha>1$ each source has exactly two marked divisors, both to exponent one. By $2\beta<1$ and Mertens' theorem,
$$
n=\sum_{p<q\in P}\left\lfloor\frac{M}{pq}\right\rfloor
=\bigl(\lambda^2/2+o(1)\bigr)M.
$$

Fix $D$ between $3\beta$ and $4\alpha$ and choose the integer $x$ uniformly in $[\lceil X^D\rceil,\lfloor 2X^D\rfloor]$. Put $N(b)=|\{p\in P:p\mid b\}|$. No point in $I=x+[1,M]$ has $N(b)>3$, because the product of four marked primes exceeds $x+M$. For any triple $p,q,r$ and offset $1\le i\le M$, the probability of $pqr\mid x+i$ is $1/(pqr)+O(X^{-D})$. Since $3\beta<D$, after normalization the sum of errors over triples is $o(1)$ per $M$. Thus
$$
 \mathbb E\#\{b\in I:N(b)=3\}=\bigl(\lambda^3/6+o(1)\bigr)M.
$$
For repeated valuations $R=\sum_{b\in I}(V_P(b)-N(b))$ the same averaging gives $\mathbb ER=o(M)$. The main terms sum to at most $\sum_{p>X^\alpha}1/[p(p-1)]$. Each prime has boundedly many powers $j\ge2$ with $p^j\le2X^D+M$. The total error in the normalized average is $O(X^{\beta-D})$. Choose a realization of $x$ in which the number of triples minus $R$ is at least its expectation.

Counting multiples of pairs in each $I$ gives
$$
 \sum_{b\in I}\binom{N(b)}2=n+o(M).
$$
For $k\le3$ we have the identity $(k-1)_+=\binom k2-1_{k=3}$. Repeated powers add exactly $R$ to the hinge, since they occur only at already marked positions. Therefore for the chosen $x$
$$
 \sum_{b\in I}(V_P(b)-1)_+\le n-\bigl(\lambda^3/6-o(1)\bigr)M.
$$
Every $B$ covering the marked demands satisfies $2n\le\sum_{b\in B}V_P(b)\le |B|+\sum_{b\in I}(V_P(b)-1)_+$, proving the stated lower bound. It does not imply $\tau(A,I)>2n$. A full cover can also count marked valuations at cofactor positions or save on the cofactor positions themselves.

## Finite example

Take $P=\{p\text{ prime}:263\le p\le1007\}$, $M=10046074$, $x=2133581607$ and all source rows divisible by two distinct primes from $P$. Since $M$ is divisible by $263\cdot269$, we have $M=\max A$. Every row contributes exactly two marked valuations. Direct counting in the target gives
$$
 n=217230,\qquad \sum_I\binom{N(b)}2=220397,\qquad
 \#\{b:N(b)=3\}=15146,\qquad R=4595.
$$
The hinge is $209846$, so the marked demands alone require at least $224614=n+7384$ positions. The integer counts and local identities are verified in `PairOnlyObstruction.lean`. An independent enumeration of target valuations is in `replay_pair_only.py`.
