# Compatible pairs of heavy and light prices

Let $y\to\infty$ and $\log y=o(\log M)$. Give the primes $p\le y$ arbitrary prices in $[0,1]$. Partition the exterior support into $H,L$, with $3/4\le w_h\le1$ for $h\in H$ and $0<w_\ell\le1/2$ for $\ell\in L$. Write
$$
 \eta=\min\left(1,\sum_{h\in H,\,h\le M^{1/3}}\frac{w_h}{h}\right),\qquad
 \Xi=\sum_{h\in H,\,\ell\in L:\;h\ell\le M}\frac{w_\ell}{h\ell}.
$$
**Theorem.** If $\Xi\le3\eta^3/400+o(1)$ and $X(n)=\sum_p w_pv_p(n)$, then for every shift of an interval $I$ of length $M$ and every $0\le t_0\le1$,
$$
 \sum_{n=1}^M(t_0+X(n)-2)_+\le
 \sum_{n\in I}(t_0+X(n)-1)_+ +o(M).
$$
The conclusion allows arbitrary total mass for the two classes and any number of families of compatible pairs. For example, $\Xi=o(1)$ suffices even if $\eta\to0$. Only pairs that can divide the same integer between 1 and $M$ consume the available margin.

**Counting profiles.** Write $u=3-\sqrt3$. When $m=\sum_{p>y}w_p/p\ge u$ the quadratic weighted-mass bound controls the canonical cap at two, as in the [theorem for prices at least 3/4](708-threequarters.md). This case allows arbitrary prices. We may therefore assume $m<u$ and $K_H=\sum_{h\in H}1/h\le4u/3$. Restore the small prime powers at the end. For exterior primes we count first occurrences: the mean extra price from higher powers on the canonical interval is $o(1)$, and restoring them increases the target hinge. Let $s\in[0,1]$ be the price of a fixed small-prime profile, including $t_0$ and capped at one, and set $d=1-s$. The common excess of the core price transfers by the [small-profile lemma](708-mass-micro.md). Write $H(n)=\sum_{h\in H}w_h1_{h\mid n}$ and $L(n)=\sum_{\ell\in L}w_\ell1_{\ell\mid n}$.

For profiles with $d\le3\eta/8$, or with $d>0$ and $\sum_{h\in H}\min(w_h/d,1)/h\ge u$, the heavy-only quadratic certificates in the [mixed mass bound](708-mixed-credit.md) control the full load including $L$. They use the full load in linear terms and two heavy labels in quadratic terms. At $d=0$ and $\eta=0$ the source hinge $(H+L-1)_+$ is at most the full linear load. Let $b$ indicate the remaining profiles. This indicator depends only on the small-prime profile. There $d>3\eta/8$ and the normalized heavy mass is below $u$.

**Combining the estimates on the remaining profiles.** For $T\ge0$ and nonnegative $h',\ell'$ the difference $(h'+\ell'-T)_+-(h'-T)_+-(\ell'-T)_+$ lies between zero and $\min(h',\ell')$. On a canonical row carrying a heavy label $h$, each light label present is compatible with it. Thus
$$
 (H+L-1-d)_+\le(H-1-d)_++(L-1-d)_+
       +\sum_{h\ell\le M}w_\ell 1_{h\ell\mid n}.
$$
On the target, $(H+L-d)_+\ge(H-d)_++(L-d)_+$. By the strict bound in the [mixed-mass argument](708-mixed-credit.md), the heavy hinges on the remaining profiles have conditional reciprocal-mean margin at least $d\eta^2/50-o(1)\ge3\eta^3/400-o(1)$. For $\eta=0$ this gives nonnegativity up to $o(1)$.

The mean contribution of compatible canonical pairs multiplied by $b$ is $\Xi\mathbb E_{\mathrm{ind}} b+o(1)$. For $h\ell\le M^{1-\delta}$ use the small-profile law on the quotient interval. The total weighted reciprocal mass of products is at most $K_Hm_L=O(1)$. At the boundary the exponent of the larger prime is at least $(1-\delta)/2$ and, with the other prime fixed, lies in an exponent band of width $\delta$. If the larger prime belongs to $H$, the other labels have total mass $m_L=O(1)$. In the opposite ordering their total mass is $K_H=O(1)$. Mertens' estimate therefore bounds the boundary error by $O(\delta)+o_\delta(1)$. Averaging over the small profile pays for the pair contribution.

**Light prices with a small-profile filter.** We need
$$
 \sum_{J} b(n)(L(n)-d(n)-1)_+\le
 \sum_{I} b(n)(L(n)-d(n))_++o(M).
$$
Apply the [two-spare-prime argument](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) with an additional multiplier $b\in[0,1]$ depending arbitrarily on the small profile. Fix $j$ and put $Y=M^{1/j}\ge y$. Along with $1-d(n)$, put the first occurrences of $y<\ell\le Y$ belonging to $L$ in the enlarged core $T$. The multiplier $b$ is measurable with respect to the valuations through $Y$. Decompose $T$ as $(T-1)_++\min(T,1)$ and transfer the common part $b(T-1)_+=bT-b\min(T,1)$. The bounded term transfers by the profile comparison through $Y$, with error tending to zero as $j\to\infty$. For the linear term, the products $b\,1_{\ell\mid n}$ for $y<\ell\le Y$ transfer by the small-core law on quotient intervals of length $\ge M^{1-1/j}$. Their total weighted error is $o(1)$ since $m_L=O(1)$.

Fix the prefix, exterior anchor and full smooth part of the quotient as in the two-spare-prime argument. The core through $Y$, and hence $b$, is fixed. Multiplication by this number in $[0,1]$ preserves the direction of the count comparison and cannot increase the absolute linear-sieve error. Levels where the target increment holds automatically require only the transfer of single monomials with coefficient $\le w_q$ and a bounded core multiplier now including $b$. For $q\le M^{1-1/\sqrt j}$ the enlarged-core law on progressions used in the cited proof bounds the total weighted error by $m_L$ times its error. For the other $q$ the reciprocal mass is $O(1/\sqrt j)+o_j(1)$. The two largest preceding primes have total price at most one by $w_\ell\le1/2$. This covers all required source levels, taking $M\to\infty$ and then $j\to\infty$. Combining the light comparison, the strict heavy margin and the pair cost proves the theorem.
