# Covering saturated pairs from intersecting groups of primes

Let $M\to\infty$. Let $P$ be a set of primes in $(M^{1/3},M^{2/3}]$ and $(P_j)_j$ a family of subsets of $P$, any two meeting in at most one prime. Put $k_p=|\{j:p\in P_j\}|$ and assume
$$
 \Delta=\sum_{p\in P}\frac{k_p}{p^2}=o(1/\log\log(3M)).
$$
Bounded membership multiplicity suffices. Let $A$ consist of **all** integers up to $M$ divisible by two distinct primes from one group. Every interval $I$ of length $M$ then admits a cover of all prime-power levels of size $2|A|+o(M)$.

There may be arbitrarily many disjoint groups, or groups sharing vertices. Each pair belongs to at most one group. Each source has exactly two marked primes, both to the first power. For a single group see `708-saturated-pairs.md`.

## One fractional choice for all groups

It suffices to treat a positive interval. For $p\in P$ let $m_p$ count the source multiples of $p$, let $N_p$ count multiples of $p$ in $I$ and set $u_p=m_p/N_p$, with zero weight for a zero denominator. Since $m_p\le\lfloor M/p\rfloor$, we have $0\le u_p\le1$. Give each target position the weight
$$
 x_b=1-\prod_{p\in P:p\mid b}(1-u_p).
$$
On each multiple of $p$ we have $x_b\ge u_p$, which meets the demand for every marked prime. The union bound gives $\sum_Ix_b\le\sum_p u_pN_p=2|A|$.

Let $\lambda_p$ be the sum of $1/q$ over $q\ne p$ sharing a group with $p$ and satisfying $pq\le M$. Counting the source multiples that contribute to $m_p$ gives
$$
u_p=\lambda_p+O(1/\log M),\qquad
u_p\le(1+O(M^{-1/3}))\sum_{j:p\in P_j}\Lambda_j,
\quad \Lambda_j=\sum_{p\in P_j}1/p.
$$
The error in $m_p$ is at most $\pi(M/p)=O(M/(p\log M))$. We also have $N_p=M/p+O(1)$ because $M/p\ge M^{1/3}$. The second inequality follows from $m_p\le(M/p)\lambda_p$ and $N_p\ge M/p-1$.

## Each unmarked prime-power level

Let $d=r^t$ with $r\notin P$ and positive source demand $s_d$. Set $H=M/d\ge M^{2/3}$, $S=\{p\in P:p\le\sqrt H\}$, $t_j=\sum_{p\in S\cap P_j}1/p$, $\mu=\sum_{p\in S}u_p/p$. Every source pair compatible with $d$ contains a prime from $S$. Distinct primes from $S$ in one group are automatically compatible and counted from both endpoints. Hence
$$
 \frac{s_d}H\le\sum_{p\in S}\frac{\lambda_p}p-
 \sum_j\sum_{p<q\in S\cap P_j}\frac1{pq}
 \le\mu-\frac12\sum_j t_j^2+O(1/\log M)+\frac\Delta2.
$$
Replacing $\lambda_p$ by $u_p$ costs $O(1/\log M)$ since $\sum_{p\in P}1/p\le\log2+o(1)$. The intersection condition gives
$$
 \sum_j\Lambda_j^2\le\Big(\sum_{p\in P}1/p\Big)^2+\Delta
 \le(\log2)^2+o(1)<1.
$$
By Cauchy–Schwarz and the bound for $u_p$, for sufficiently large $M$ we have $\mu^2\le(1+O(M^{-1/3}))^2\sum_j\Lambda_j^2\sum_jt_j^2\le\sum_jt_j^2$.

Apply Bonferroni on the target to the primes in $S$. Each product $pq$ of distinct primes from $S$ is at most $H$. As $\gcd(r,pq)=1$, the condition $dpq\mid b$ gives $H/(pq)+O(1)$ candidates. Counting the primes with $u_p>0$ incurs total error $O(\pi(\sqrt H)^2+\pi(\sqrt H))=O(H/\log^2 M)$. Therefore the weight on multiples of $d$ is at least
$$
 H(\mu-\mu^2/2)-O(H/\log^2 M)
 \ge s_d-O\left(H\left(\frac1{\log M}+\Delta\right)\right).
$$
The sum of positive deficits is $o(M)$ by $\sum_{r^t\le M}1/r^t=O(\log\log(3M))$ and the hypothesis on $\Delta$.

## Integral cover

For each level impose the smaller of its source demand and the fractional mass already attained. Minimize cost in $[0,1]^I$. An optimal vertex has at most $o(M)$ fractional coordinates, since there are at most $\pi(M)+O(\sqrt M\log M)=o(M)$ relevant constraints. Round these coordinates up. Make up each remaining integer deficit by adding multiples of that level. They exist because the target has at least as many multiples of each prime power as $[1,M]$. The total additional cost is $o(M)$.

The joint budget argument, including Cauchy–Schwarz for any finite list of rational pairs, is checked in `CliqueBankBudget.lean`. The divisor counts and limiting argument are proved above.
