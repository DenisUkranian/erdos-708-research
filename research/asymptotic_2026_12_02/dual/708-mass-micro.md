# Arbitrary small-prime prices in the reciprocal-mass criterion

**Theorem.** Let $\log y=o(\log M)$ and let $0\le w_p\le1$ for primes $p\le M$. Suppose that the reciprocal mass of the active primes beyond $y$ satisfies
$$
 K_M=\sum_{p>y:\ w_p>0}\frac1p\le1+o(1).
$$
Prices at $p\le y$ are arbitrary. Set $X(m)=\sum_{p\le M}w_pv_p(m)$. For every interval $I$ of $M$ consecutive positive integers and every $0\le t_0\le1$,
$$
 \sum_{a=1}^M(t_0+X(a)-2)_+\le
 \sum_{b\in I}(t_0+X(b)-1)_+ + o(M)
$$
uniformly in the shift and prices given upper bounds tending to zero for $\log y/\log M$ and $(K_M-1)_+$. The total reciprocal mass of all active primes may diverge. We may increase $y$ to $\max(y,\log M)$ and assume $y\to\infty$.

## The small-prime distribution on long intervals

Fix $k\ge1$ and $0<\delta<1/2$. Let $J$ be an interval of length $H\ge M^\delta$, allowing a unit change from endpoint rounding. For uniform $n\in J$, the vector $a_p=\min(v_p(n),k)$ for $p\le y$ has total-variation distance $o_{k,\delta}(1)$ from the independent truncated geometric model $\Pr(a_p\ge j)=p^{-j}$ for $1\le j\le k$. The bound is uniform in the shift.

Indeed, set $h=\prod_{p\le y}p^{a_p}$. In both models the mean of $\log h$ is at most
$$
 k\sum_{p\le y}(\log p)(1/p+O(1/H))\ll k(\log y+y/H)=o(\log H).
$$
Thus $\Pr(h>H^{1/2})=o(1)$ uniformly, by Markov's inequality. For each profile with $h\le H^{1/2}$ we need $h\mid n$ and the exclusion from $n/h$ of all primes in $P_h=\{p\le y:a_p<k\}$. The fundamental lemma of the linear sieve in a quotient interval of length $T=H/h$ gives
$$
 \#\{n\in J:(\min(v_p(n),k))_{p\le y}=(a_p)\}
   =T\prod_{p\in P_h}(1-1/p)(1+o_{k,\delta}(1)).
$$
Sieve to level $T^{1/2}$. The remainders from counts of multiples total $O(T^{1/2})$, while $\log(T^{1/2})/\log y\to\infty$ and $\prod_{p\in P_h}(1-1/p)\gg1/\log(2y)$ uniformly in $P_h$. Mertens' theorem for all primes gives the dimension-one sieve bound for this subfamily. Dividing the main term by $H$ yields exactly the independent probability of the given profile. Summing the relative errors and adding the tail $h>H^{1/2}$ proves the claim.

## Transfer of polynomials depending on the small-prime profile

The external labels $Q=\{p>y:w_p>0\}$ have costs $x_p=\log p/\log M$. A feasible set $E$ has squarefree modulus $q(E)=\prod_{p\in E}p\le M$ and reciprocal weight $1/q(E)$. Assign to each truncated small-prime profile $A'=(a_p)_{p\le y}$ a polynomial $G_{A'}$ supported on feasible monomials, with $|c_{A',E}|\le C^{|E|}$ for fixed $C\ge1$, including $|c_{A',\varnothing}|\le1$. For every interval $J$ of length $M$,
$$
 \frac1M\sum_{n\in J} G_{A'(n)}\left((1_{p\mid n})_{p\in Q}\right)
 =\mathbb E_{A'\text{ independent}}\sum_{E:q(E)\le M}\frac{c_{A',E}}{q(E)} +o_C(1).
$$
For $q(E)\le M^{1-\delta}$ apply the distribution estimate to $J/q(E)$: multiplication by $q(E)$ leaves the small-prime profile unchanged. The normalized error for one monomial, including the quotient-length rounding, is $o_{k,\delta}(1) C^{|E|}/q(E)$. The sum of the absolute reciprocal bounds is at most $\exp(CK_M)=O_C(1)$.

For $M^{1-\delta}<q(E)\le M$ the combined absolute contribution to the two sides is at most $3\sum C^{|E|}/q(E)$, since a target interval contains at most $2M/q(E)$ multiples. Terms of degree greater than $j$ are bounded by the tail of $\sum_m(CK_M)^m/m!$. For $|E|\le j$ fix the product $b$ of all factors except the largest prime $p$. This prime is in $[M^{(1-\delta)/j},M]\cap(M^{1-\delta}/b,M/b]$. The interval of possible logarithmic exponents has width at most $\delta$ and lower endpoint at least $(1-\delta)/j$. Its reciprocal prime mass is $O_j(\delta)+o_j(1)$ by Mertens' theorem. Summation over $b$ costs $O_C(1)$. Choose $j$ large, then $\delta$ small, then $M$ large. This proves transfer for each fixed $k$.

## Hinge comparison and removal of the truncation

Replace each external valuation by its first-occurrence indicator and each small-prime valuation by $a_p=\min(k,v_p(n))$. The target penalty decreases. The normalized loss on the canonical interval is at most
$$
 \sum_{p>y}\frac{1}{p(p-1)}
 +\sum_p\frac{p^{-k}}{p-1},
$$
whose upper limit tends to zero as $k\to\infty$. Set $T=t_0+\sum_{p\le y}w_p a_p$, $t=\min(T,1)$, and $W=\sum_{p\in Q}w_p1_{p\mid n}$. On the target,
$$
 (T+W-1)_+=(T-1)_++(t+W-1)_+,
$$
and on the source $(T+W-2)_+\le(T-1)_++(t+W-2)_+$. Although $T$ may be unbounded, the common term is $(T-1)_+=T-t$. By counting multiples of $p^j$, $j\le k$, the canonical sum of $T$ is no larger than its shifted sum. The means of the bounded quantity $t$ differ by $o(1)$ by total-variation transfer. Thus the canonical mean of the common term exceeds the shifted one by at most $o(1)$.

For each profile with $t<1$, apply the [conditional root comparison](708-hinge.md), with the original $w_p$ restored. It gives polynomials $H_t,V_t$ with coefficient bound $32^{|E|}$, $H_t\le(t+W-1)_+$ on all masks and $V_t\ge(t+W-2)_+$ on feasible masks. For $K_M\le1+\eta_M$ the reciprocal mean of $V_t-H_t$ is at most $\eta_M K_M\exp(2K_M)$: each rooted term costs at most $\eta_Me^{K_M}$ times its reciprocal product, and the sum of those products is at most $K_Me^{K_M}$. Take $\eta_M=(K_M-1)_+=o(1)$. For $t=1$ take $H_t=V_t=W$. Canonical masks are feasible. Apply the transfer lemma to $V_t$ on the canonical interval and to $H_t$ on the target. This gives the truncated result, and $k\to\infty$ proves the theorem.

For $t_0=0$, valuation-cover duality and upward rounding of an optimal vertex at a cost of at most $\pi(M)=o(M)$ give a cover of size $2n+o(M)$ for the demands of any $A$ on the prescribed support. If $n\ge\rho M$ for fixed $\rho>0$, the error is $o(n)$. The argument requires the external reciprocal-mass hypothesis.
