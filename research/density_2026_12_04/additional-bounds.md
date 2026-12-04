# Supplementary bounds for arbitrary shifts and for rationally aligned intervals

## A bound uniform over all shifts

Let $A\subseteq[2,M]$ have size $n\ge\rho M$ and maximum $M$, with $0<\rho\le 1$ fixed. For any interval $I$ of $M$ consecutive positive integers let $\tau(A,I)$ be the least cardinality of a subset whose product is divisible by $\prod A$. Set $L=1+\log(1/\rho)$. Then, uniformly in $A,I$ as $M\to\infty$,

$$\tau(A,I)\le\left(3-\frac{\rho\log(2+L)}{100L}\right)n+o_\rho(n).$$

The argument sharpens the density dependence obtained from the second moment in [BelowThree_RU.md](../asymptotic_2026_12_02/dual/BelowThree_RU.md). It uses the two transfer estimates there. All analytic input estimates from that proof are cited below.

**Input estimates.** For $w_p\in[0,1]$, let $X(b)=\sum_{p\le M}w_pv_p(b)$ and $\Phi_A(X)=\sum_A X-\sum_I(X-1)_+$. If $m=\sum w_p/p\ge 3-\sqrt3$, the cited mass comparison gives $\Phi_A(X)\le 2n+o(M)$. Assume henceforth $m<3-\sqrt3$. Set $\delta=\rho/10$, let $H$ comprise the primes $p>\log M$ of price at least $1-\delta$, and let $G\subseteq A$ comprise the rows containing three or more distinct primes in $H$. Put $X_H(b)=\sum_{p\in H}w_pv_p(b)$. The tiered-spares estimate and heavy-price comparison in the cited note give

$$\Phi_A(X)\le 3n-\delta|A\setminus G|+o(M),\qquad \Phi_A(X_H)\le2n+o(M).$$

The same note proves that, on each quotient obtained by dividing by any power $p^j$ with $p\notin H$ and $p^j$ dividing an element of $G$, the frequency in the shifted interval of rows hit by $H$ dominates, up to a uniform $o(1)$, the canonical frequency of rows hit at least three times by $H$. The quotient length is at least $(\log M)^3$. These estimates hold for arbitrary shifts.

**Cap the residual prime contributions.** Write $Y(b)=\sum_{p\notin H}\min(w_pv_p(b),1)$. The surplus $D=X-X_H-Y$ is a sum of nonnegative prime-power divisor increments and $X_H+Y\ge1$ wherever $D>0$. It follows that $(X-1)_+=(X_H+Y-1)_++D$. The full target contains at least as many multiples of each prime power as $[1,M]$, which gives $\Phi_A(X)\le\Phi_A(X_H+Y)$. The series defining a surplus is finite on every fixed input interval, even if target valuations are unusually large.

The contribution $Y$ is another nonnegative sum of level increments $d_{p,j}=\min(jw_p,1)-\min((j-1)w_p,1)\le w_p$. On summing the quotient estimate, one gets

$$\sum_GY\le\sum_{b\in I:X_H(b)>0}Y(b)+o(M).$$

Indeed $\sum_{p,j}d_{p,j}/p^j\le\sum_p w_p/(p-1)\le m+1<2.27$, since $\sum_{k\ge2}1/(k(k-1))=1$. On the target set where $X_H>0$, the increment in its hinge on adding $Y$ is at least $Y-\delta$. On the complement it is nonnegative. Thus

$$\Phi_A(X)\le 2n+\delta M+\sum_{A\setminus G}Y+o(M).$$

**Control the exceptional load.** For uniform $a\in[1,M]$ and arbitrary $s>0$,

$$\log\mathbb E e^{sY(a)}\le (e^s-1)\sum_p\frac{w_p}{p-1}\le2.27(e^s-1).$$

To verify this, expand the product $\prod_p e^{s\min(w_pv_p,1)}$ into nonnegative prime-power divisor increments. A canonical divisor occurrence has probability at most its reciprocal. This bounds the expectation by the product of its one-prime expectations in the independent geometric model $\Pr(V_p\ge j)=p^{-j}$. For $0\le u\le1$, $e^{su}-1\le (e^s-1)u$, and $\mathbb E\min(w_pV_p,1)\le w_p/(p-1)$. Taking logarithms gives the claim.

Set $\eta=\rho\log(2+L)/(100L)$, $s=\log(2+L)$. If a sequence satisfies $\Phi_A(X)\ge(3-\eta)n-o(n)$, the tiered estimate gives $k=|A\setminus G|/n\le s/(10L)+o_\rho(1)$. Conditional Jensen on the event $a\in A\setminus G$ gives, with the value at $k=0$ taken by continuity,

$$\frac1n\sum_{A\setminus G}Y\le\frac{k}{s}\left[2.27(1+L)+\log\frac1{\rho k}\right].$$

The right-hand side is increasing in $k$ for $0<k\le1$. Using $s>1$, $\log 10<2.31$, $\log L\le L-1$ gives

$$\limsup\frac1n\sum_{A\setminus G}Y\le\frac{2.27(1+L)+L-1+\log(10L/s)}{10L}\le\frac{4.27L+2.58}{10L}\le0.685.$$

Hence $\limsup\Phi_A(X)/n\le 2.785$, whereas $\eta\le\log(3)/100<0.011$, a contradiction. In the last comparison $\log(2+L)/L$ decreases on $[1,\infty)$. The usual LP rounding adds at most $\pi(M)=o_\rho(n)$ positions. This proves the displayed bound.


## A stronger dependence for small fixed densities

Under the same hypotheses one also has

$$\tau(A,I)\le\left(3-\frac{\log(2+L)}{10^7 L^2}\right)n+o_\rho(n),\qquad L=1+\log(1/\rho).$$

The stronger of the two displayed improvements can be used at each fixed density. Here the deterioration as $\rho\downarrow0$ is only logarithmic. The proof combines a strict version of the heavy-prime transfer with a lower-tail estimate for many light primes on an arbitrary shifted interval. The cutoff exponents and truncation orders in the proof are fixed when $M\to\infty$.

### Extra capacity in the triple comparison

Define $\beta=1/(10000L)$ and $\delta=\beta/100$. Redefine $H,G,X_H,Y$ with this new $\delta$. Since $m<3-\sqrt3$ and $\delta\le 10^{-6}$, $\sum_{p\in H}1/p<1.42$. On a quotient of length $U$, put $b=\sum_{p\in H,\ p\le\sqrt U}1/p$. Write $T$ for the shifted frequency of a hit from $H$ and $S$ for the canonical frequency of at least three hits. If $b\le.98$, the two-term union estimate gives $T\ge b-b^2/2-o(1)$ and every canonical triple contains at least two small labels, giving $S\le b^2/2$. Hence $T\ge1.03 S-o(1)$. If $b\ge.98$, Cauchy using the first two moments gives $T\ge b/(1+b)-o(1)\ge .98/1.98-o(1)$. The canonical third moment yields $S\le1.42^3/6$, so in this range also $T\ge1.03 S-o(1)$. The little-oh terms are uniform in $U$ and the sifted set, by the floor bounds for singletons and pairs up to $\sqrt U$. Applying this on quotients as before proves

$$\sum_{b\in I:X_H(b)>0} V(b)\ \ge\ 1.03\sum_{a\in G} V(a)-o(M)$$

for $V=Y$ or any restriction of $Y$ to a subset of its bases. The tiered and pure-heavy bounds still apply with this $\delta$.

### Light prices of small total mass

Let $Q$ denote the portion of $Y$ on prices $0<w_p<\beta$ and let $Z=Y-Q$. Put $m_Q=\sum_{0<w_p<\beta}w_p/p$. Whenever $Z$ is positive it is at least $\beta$. On targets hit by $H$,

$$ (X_H+Z-1)_+-(X_H-1)_+\ge (Z-\delta)_+\ge .99 Z.$$

Since $.99\cdot1.03>1$, transfer pays all of $\sum_G Z$. If $m_Q<.01$, the uniform canonical model bound gives

$$\log\mathbb E_J e^{Q/(2\beta)}\le 4m_Q/\beta.$$

Indeed, ignoring caps only enlarges the independent-geometric product. With $r=e^{w_p/(2\beta)}\le\sqrt e$, each log-factor is at most $(r-1)/(p-r)\le4w_p/(\beta p)$, since $r-1\le(\sqrt e-1)w_p/\beta$ and $p-r\ge(1-\sqrt e/2)p$. Conditional Jensen on $A$ now gives $\sum_AQ/n\le8m_Q+2\beta\log(1/\rho)\le .0802$. Dropping $Q$ on all targets and using its source bound yields

$$\Phi_A(X)\le 2.081n+\sum_{A\setminus G}Y+o(M).$$

### Light prices of large total mass

Suppose $m_Q\ge.01$. We claim the proportion of $b\in I$ with $Y(b)<\beta$ is at most $\rho/100+o_\rho(1)$. Fix $k=\lceil10/\beta\rceil$, $z=M^{1/(4k+4)}$, and define $T(b)=\sum_{p\le z,\ 0<w_p<\beta}w_p1_{p\mid b}$. Then $T\le Y$. By Mertens' theorem the light reciprocal mass lost on $p>z$ is at most $\beta\log(4k+4)+o_\rho(1)<.002+o_\rho(1)$. The numerical bound follows from $4k+4\le48/\beta$, monotonicity of $u\log(48/u)$ for $0<u\le10^{-4}$, and $10^{-4}\log 480000<.002$. Thus the retained weight mass is at least $.008$ for all sufficiently large $M$.

Set $a_p=1-e^{-w_p/\beta}$ on the retained labels, $B=\sum a_p/p$. For $u\in[0,1]$, $u/2\le1-e^{-u}\le u$, giving $.004/\beta\le B\le1.27/\beta$. Expand $e^{-T/\beta}=\prod_p(1-a_p1_{p\mid b})$ by the upper Bonferroni inequality through order $2k$. This inequality follows, for example, by independent thinning with retention $a_p$. For each retained level of this expansion the interval frequency of a subset's joint divisibility differs from the reciprocal of its product by at most $1/M$. All products are distinct squarefree integers below $z^{2k}\le M^{1/2}$, including across degrees, so the total error is $O(M^{-1/2})$. In the independent model the even partial sum exceeds the full product by at most the next elementary symmetric sum. Therefore

$$\mathbb E_I e^{-T/\beta}\le e^{-B}+\frac{B^{2k+1}}{(2k+1)!}+O(M^{-1/2})\le e^{-.004/\beta}+(.18)^{2k+1}+O(M^{-1/2}).$$

On $\{Y<\beta\}$ the exponential is at least $e^{-1}$. Since $1/\beta=10000L$ and $\rho=e^{1-L}$, Markov gives the stated bound $\rho/100+o_\rho(1)$.

On every target hit by $H$, the increment of its hinge is at least $.99Y-\delta 1_{Y<\beta}$. Indeed this follows from $(Y-\delta)_+$ by testing $Y\ge\beta$ and $Y<\beta$. Apply the strict transfer to $Y$. The contribution of the exceptional target indicator costs at most $\delta n/100+o_\rho(n)$. This gives the preceding bound with $2.081n$ in this case also.

### The exceptional source load

Set $s=\log(2+L)$ and $\eta=\delta s/(10L)=s/(10^7L^2)$. A witness at least $(3-\eta)n-o(n)$ again has $|A\setminus G|/n\le s/(10L)+o_\rho(1)$ by the tiered inequality. The all-orders capped exponential estimate and the identical conditional Jensen calculation in the preceding proof give $\sum_{A\setminus G}Y/n\le .685+o_\rho(1)$. Thus the upper bound on the limiting dual ratio is $2.766$, whereas $3-\eta>2.99$. Rounding proves the theorem.


## A two-scale bound for large dual reciprocal mass

Let $J=[1,M]\cap\mathbb Z$, $A\subseteq J\setminus\{1\}$, $n=|A|$, and
let $I$ be any interval of $M$ positive integers. For $0\le w_p\le1$ put
$X(v)=\sum_{p\le M}w_p v_p(v)$ and
$$
\Phi_A(w)=\sum_{a\in A}X(a)-\sum_{v\in I}(X(v)-1)_+ .
$$
Here $v_p$ is the prime-adic valuation and $x_+=\max(x,0)$.

**Theorem.** If $\sum_{p\le M}w_p/p\ge 63/50$, then uniformly in $A,I,w$,
$$
\Phi_A(w)\le 2n-M/20000+o(M).
$$

We use the canonical-interval sieve underlying the project's [earlier
mass threshold](../asymptotic_2026_12_02/dual/MassThreshold_RU.md).
Write $D(z)=\rho(e^z)$, where $\rho$ is the Dickman function. Hildebrand's
theorem bounds the proportion of $[1,H]$ avoiding a set of primes of
reciprocal sum $z\le L$ below by $D(z)-o_L(1)$ as $H\to\infty$, uniformly
in the set. The function $D$ is decreasing and convex since
$D'(z)=-\rho(e^z-1)$. [Hildebrand's theorem in Tao, Theorem 1.2](https://terrytao.wordpress.com/wp-content/uploads/2026/02/erdos783-2.pdf).

Set $t=63/50$. Decrease the weights to $0\le u_p\le w_p$ so that
$\sum u_p/p=t$, and retain each prime independently with probability $u_p$.
For $v$ uniform on $J$ let $K$ count its distinct retained prime divisors.
Then $\mathbb E K=t+o(1)$, with error at most $\pi(M)/M$. By concavity,
$\min(X(v),2)\ge\mathbb E[\min(K,2)\mid v]$. The pointwise inequality
$$
\min(k,2)\ge k-\tfrac13\binom{k}{2}+\tfrac13 \mathbf{1}_{k=2}
$$
follows by checking $k\le4$ and using $(k-3)(k-4)\ge0$ for $k\ge5$.
For $p<q$ with $pq\le M$, put $H=\lfloor M/(pq)\rfloor$. Upon conditioning
on retention of $p,q$ and $pq\mid v$, the quotient $v/(pq)$ is uniform on
$[1,H]$. Let $P_{pq}$ be the probability it avoids all other retained
primes. Summing the disjoint ways to have $K=2$ gives
$$
\mathbb E\min(K,2)
 \ge t-\tfrac13\sum_{p<q,\,pq\le M} u_pu_q
                  \frac{\lfloor M/(pq)\rfloor}{M}(1-P_{pq})-o(1).
$$

Write $F(\alpha)=\sum_{p\le M^\alpha}u_p/p$, $b=F(1/3)$ and
$d=\sum_p(u_p/p)^2$. For $pq\le M/\log M$, the sieve gives
$P_{pq}\ge D(t)-o(1)$. Indeed, the random reciprocal sum $S$ of retained
primes $r\le H$ other than $p,q$ has mean at most $t$. For fixed $L$ the
average sieve bound is at least
$\mathbb E D(S)-D(L)-o_L(1)\ge D(t)-D(L)-o_L(1)$.
First send $M$ to infinity, then $L$ to infinity. The discarded pairs
$M/\log M<pq\le M$ have harmonic weight $o(1)$. For fixed $p<q$ in this
range, $q$ runs through a multiplicative window of ratio at most $\log M$
whose lower endpoint is at least $\sqrt{M/\log M}$. Mertens' theorem bounds
its reciprocal prime mass by $o(1)$ uniformly, and $\sum u_p/p=t$.

Two disjoint ranges improve this baseline.

* If $p,q>M^{1/3}$ and $pq\le M/\log M$, then $H\le M^{1/3}$, so the
  same sieve gives $P_{pq}\ge D(b)-o(1)$. In bounding the loss above,
  replace $\lfloor M/(pq)\rfloor/M$ by $1/(pq)$, extend the bound over
  all pairs, and use the improved coefficient $1-D(b)$ for the whole
  large-prime range. The extension is legitimate for $pq>M$ because its
  added loss is nonnegative. The $M/\log M<pq\le M$ exceptions cost $o(1)$.
  Twice the harmonic weight of the large-prime range is
  $(t-b)^2-o(1)$ since its diagonal is at most $tM^{-1/3}$.
* Fix $0<\varepsilon<1/6$ and take $p,q\le M^{1/6-\varepsilon}$.
  Write $s=u_p/p+u_q/q$ and let $N$ count the remaining marked prime
  divisors of a uniform integer in $[1,H]$. Its conditional mean is at
  most $t-s$. Write $C_j=\mathbb E\binom Nj$. We have $3C_3\le t C_2$,
  since, conditional on any two given marked divisors of the uniform
  integer, the chance that an additional distinct prime $r$ is a marked
  divisor is at most $u_r/r$. All products of two distinct remaining
  primes at most $M^{1/3}$ are at most $M^{2/3}$, while
  $H\ge M^{2/3+2\varepsilon}-1$. Counting their multiples gives
  $C_2\ge ((b-s)^2-d)/2-o_\varepsilon(1)$: the relative error in replacing
  each $\lfloor H/(r_1r_2)\rfloor/H$ by $1/(r_1r_2)$ is
  $O(M^{-2\varepsilon})$. Bonferroni now yields
  $$
  \begin{split}
  P_{pq}&\ge 1-\mathbb E N+C_2-C_3\\
  &\ge 1-t+s+\tfrac{1-t/3}{2}\big((b-s)^2-d\big)-o_\varepsilon(1)\\
  &\ge 1-t+\tfrac{1-t/3}{2}(b^2-d)-o_\varepsilon(1).
  \end{split}
  $$
  The last step uses $(1-t/3)b\le(1-t/3)t<1$.
  Mertens' theorem bounds $F(1/6-\varepsilon)$ below by
  $(b-\log((1/3)/(1/6-\varepsilon)))_+-o_\varepsilon(1)$.
  Deleting the diagonal costs at most $d$ from twice the harmonic pair
  weight. As $\varepsilon\downarrow0$, the resulting lower bound on twice
  that weight is $((b-\log 2)_+^2-d)_+$ up to a vanishing error.

Take $D_0=0.015$, a lower bound for $D(t)$ certified below. The total
harmonic weight of all distinct unordered pairs is $(t^2-d)/2$. Combining
the three estimates, first at fixed $\varepsilon$ and then letting
$\varepsilon\downarrow0$, gives the uniform bound
$$
\begin{split}
\mathbb E\min(K,2)\ \ge\ &
 t-\frac{(1-D_0)(t^2-d)}6
 +\frac{(t-b)^2(D(b)-D_0)}6\\
 &+\frac{((b-\log 2)_+^2-d)_+}6
 \left(1-t+\frac{1-t/3}{2}(b^2-d)-D_0\right)_+ -o(1).
\end{split}
$$

For $d\ge0.005$ the first two terms $t-(1-D_0)(t^2-d)/6$ already exceed
$1+1/20000$. For $d\le0.005$, discard $d$ in the baseline and replace
$d$ by $0.005$ in the last two positive-part factors. For a row $x\le b\le y$
of the next table, bound $t-b$ by $t-y$ from below, $D(b)$ by the indicated
lower bound for $D(y)$, and both increasing factors in the last term by
their values at $x$. Use $\log 2<0.694$. The last column rounds the
resulting lower bound for the excess over $1$ down in units of $10^{-7}$.

| $x$ | $y$ | lower bound for $D(y)$ | excess in units of $10^{-7}$ |
|---:|---:|---:|---:|
| 0 | 0.97 | 0.100 | 5604 |
| 0.97 | 1.00 | 0.086 | 1689 |
| 1.00 | 1.03 | 0.073 | 805 |
| 1.03 | 1.06 | 0.061 | 2369 |
| 1.06 | 1.09 | 0.051 | 6040 |
| 1.09 | 1.26 | 0.015 | 10920 |

For the conclusion, every prime power has at least as many multiples in
$I$ as in $J$, so $\sum_I X\ge\sum_J X$. Also
$\sum_{a\in A}X(a)\le 2n+\sum_J(X-2)_+$. Using
$\sum_I (X-1)_+\ge\sum_I X-M$ gives
$\Phi_A(w)\le 2n+M-\sum_J\min(X,2)$. The table gives the stated margin.

The companion script `verify_mass.py` checks the six bounds using integer and rational arithmetic only.
The identity $u\rho(u)=\int_{u-1}^{u}\rho(v)\,dv$ and a right endpoint
sum imply $(j-1)\rho(j/h)\ge\sum_{i=j-h+1}^{j-1}\rho(i/h)$ for $j>h$.
The exponential upper bound uses the Taylor sum through degree $20$ and a
geometric majorant for the remaining terms. A separate assertion certifies
$\log 2<0.694$ using a lower Taylor sum.
## Partial rational alignment in Erdős problem 708

Write $J=\{1,\ldots,M\}$, let $A\subseteq J$ have $n$ elements, and let $I$ be any interval of $M$ consecutive integers, including intervals meeting zero. For a prime $p\mid L=\operatorname{lcm}(A)$ write $e_p=v_p(L)$. Let $H(A,I)$ be the minimum size of a subset $B\subseteq I$ such that, simultaneously for $p\mid L$ and $1\le j\le e_p$,
$$
 \#\{b\in B:p^j\mid b\}\ \ge\ \#\{a\in A:p^j\mid a\}.
$$
Zero is a multiple of every positive integer. These inequalities imply $\prod A\mid\prod B$. The minimum size for product divisibility alone is denoted by $\tau(A,I)$.

**Theorem.** Consider any sequence with $M\to\infty$. Suppose there are integers $s\ge1,N$ and real $U\ge2$ such that
$$
 \max_{b\in I}|sb-N|\le M^{1+o(1)},\qquad U=M^{o(1)},\qquad
 \sum_{\substack{p\mid L,\ p>U\\p\nmid N}}\frac1p=o(1).
 \tag{1}
$$
Then $H(A,I)\le n+o(M)$. In particular $\tau(A,I)\le n+o(n)$ whenever $n\ge\rho M$ for a fixed $\rho>0$. The leading coefficient one is optimal at each fixed positive limiting density, as is seen by taking $I=J$ and $A$ to be its $n$ largest elements, with $n\le M-1$. The product of the $n-1$ largest elements of $J$ is smaller than $\prod A$.

The coefficient-one theorem under the stronger $L\mid N$, $\gcd(s,L)=1$ hypothesis, including its simultaneous prime-power version, appears in the repository's December 2 note [shifts.md](../asymptotic_2026_12_02/foundations/density/shifts.md). The proof below is an adaptation of its moment comparison. Condition (1) allows arbitrary common factors of $s,L$, drops all requirements at small primes, requires only first powers at large primes, and allows large exceptional primes of vanishing reciprocal mass. Since $s(M-1)\le2\max_I|sb-N|$, we may increase $U$ to include $s$ and $\log(2M)$, so that $s\le U\to\infty$ and $U=M^{o(1)}$.

## The linear program for the congruence theorem

Put one variable $t_b\in[0,1]$ at each $b\in I$, minimize $\sum_b t_b$, and impose the displayed divisibility counts with $t_b$ in place of the selection indicator. The all-ones vector is feasible since there are at least $\lfloor M/p^j\rfloor$ multiples of $p^j$ in $I$. Set
$$
 D_M=\sum_{p\mid L}e_p\le\pi(M)+O(\sqrt M\log M)=o(M).
$$
A vertex has at most $D_M$ fractional coordinates, since otherwise the corresponding columns of the constraint matrix have a nonzero linear dependence and a sufficiently short displacement in either direction stays feasible. Rounding a minimizing vertex upwards therefore costs $o(M)$.

By finite-dimensional linear programming duality, the fractional minimum is the maximum of
$$
 \Phi(w)=\sum_{a\in A}X(a)-\sum_{b\in I}(X(b)-1)_+,\qquad
 X(v)=\sum_{p,j}w_{p,j}\mathbf{1}_{p^j\mid v},\qquad w_{p,j}\ge0 .
$$
We may assume $\sum_j w_{p,j}\le1$ separately for every $p$. For a prime exceeding this cap, truncate its partial sums at one. Every decreased coordinate is at or above the first level at which the partial sum reaches one. On multiples of this level the new $X$ remains at least one, so the change in the hinge there is exactly the change in $X$. The gain in the dual objective from lowering a coefficient by $u$ is thus $u$ times the excess of the interval's count over the demand for that level. This gain is nonnegative. Applying the truncation to each prime gives the asserted restriction.

Set $C(x)=\min(x,1)$ for $x\ge0$, and write averages over the two intervals as $E_J,E_I$. From $\sum_A X\le n+\sum_J(X-1)_+$ and $\sum_I X\ge\sum_J X$, we obtain
$$
 \Phi(w)\le n+M\bigl(E_I C(X)-E_J C(X)\bigr).
 \tag{2}
$$
It suffices to show the difference on the right has nonpositive limit superior for every sequence of capped weights.

## Estimates on the initial interval

Let $\mu=\sum_{p,j}w_{p,j}p^{-j}$. For independent geometric variables $V_p$ with $\Pr(V_p\ge j)=p^{-j}$, set $X^*=\sum_p X_p^*$ with $X_p^*=\sum_j w_{p,j}\mathbf{1}_{V_p\ge j}\in[0,1]$. Each monomial in the prime-power indicators has expectation $1/d$ in this independent model, where $d$ is their least common multiple. Its average on $J$ is $\lfloor M/d\rfloor/M\le1/d$. Since the coefficients and the power series of the exponential are nonnegative, this gives
$$
 \mu-D_M/M\le E_J X\le\mu,\qquad E_J X^2\le\mu^2+\mu,\qquad
 E_J e^{cX}\le E e^{cX^*}\le \exp((e^c-1)\mu)\quad(c>0).
$$
The square bound uses $\sum_p\operatorname{Var}(X_p^*)\le\mu$. The exponential estimate uses $e^{cy}\le1+(e^c-1)y$ for $0\le y\le1$. If $\mu\to\infty$, the first two bounds give $E_J(X-\mu)^2\le\mu+2\mu D_M/M$, so $C(X)\to1$ in probability on $J$. As $C\le1$, (2) follows in this case. By passing to subsequences, it remains to handle bounded $\mu$.

## Moment comparison for bounded reciprocal mass

Fix a positive integer $D$. Form $Y(v)$ from $X(v)$ by retaining, for $p\le U$, the levels $j\le D$, and for $p>U$, only first levels with $p\mid N$. The average lost load on either interval is at most
$$
 \sum_{m\ge2}\sum_{j>D}m^{-j}
 +\sum_{m>U}\frac1{m(m-1)}
 +\sum_{\substack{p\mid L,\ p>U\\p\nmid N}}\frac1p
 +D_M/M\ \ll\ 2^{-D}+o(1).
 \tag{3}
$$
Indeed every level occurs at most $M/p^j+1$ times, including when the interval contains zero. Put $\widetilde Y(b)=Y(b)$ on $I$ except that $\widetilde Y(b)=0$ if $sb=N$. This changes the mean of the capped function by at most $1/M$.

For each fixed integer $k\ge1$, we claim
$$
 E_I \widetilde Y^k-E_JY^k=o(1).
 \tag{4}
$$
In a monomial of $Y^k$, the least common multiple $d$ of the $k$ selected prime powers has at most $k$ distinct prime factors. The combined coefficient of a given $d$ is at most $(kD)^k$, since each factor has at most $kD$ possible levels once $d$ is fixed. For $d\le M$ the two counts differ by at most two, allowing for the omitted row. There are $o_k(M)$ integers $d\le M$ with at most $k$ distinct prime divisors. To see this, count primes up to $M^{1/3}$ dividing a uniform integer in $J$. Its mean is $\sum_{p\le M^{1/3}}1/p+o(1)\to\infty$. Its variance is at most this mean plus $o(1)$ by counting pairs, with total error $O(M^{-1}M^{2/3})$. Chebyshev's inequality proves the assertion. This takes care of all $d\le M$.

For $d>M$, the monomial vanishes throughout $J$. Put $T=\max(M,\max_{b\in I}|sb-N|)$ and $V=\max(2,U,(T/M)U^{kD})=M^{o(1)}$. Factor $d=d_0d_1$, with all prime divisors of $d_0$ at most $U$. Then $d_0\le U^{kD}$. If the monomial occurs at a retained row $b$, all prime divisors of $d_1$ occur to their first powers, divide $b$, and divide $N$. Consequently $d_1\mid t=sb-N\ne0$ and
$$
 |t|/d_1\le TU^{kD}/M\le V .
$$
Thus $t$ has at most $k$ distinct prime divisors above $V$. The set $E\subset I$ of nonzero-offset rows with this property has size $o(M)$. Indeed the number of prime divisors $V<p\le M^{1/3}$ of $t$, set to zero at the omitted row, has mean $\lambda+o(1)$ and variance $\le\lambda+o(1)$, where $\lambda=\sum_{V<p\le M^{1/3}}1/p\to\infty$ by the prime harmonic estimate and $V=M^{o(1)}$. Each prime and each product of two distinct primes here is coprime to $s\le U$, so its divisibility condition picks a single residue class for $b$, with counting error at most two even after removing $t=0$. Again the total pair-counting error is $o(1)$ after normalization. Apply Chebyshev's inequality.

Write $W(b)$ for the part of $Y(b)$ supported on primes at most $V$. Each prime above $V$ contributing to $Y(b)$ divides $t$, so on $E$ we have $Y(b)\le W(b)+k$. The $2k$-th moment of $W$ on $I$ is bounded uniformly. All moduli in its expansion are at most $V^{2kD}=M^{o(1)}$, have coefficients bounded by $(2kD)^{2k}$, and their counts differ from those on $J$ by at most one. Hence $E_IW^{2k}\le E_JX^{2k}+o(1)=O_{k,\sup\mu}(1)$. Cauchy–Schwarz gives $M^{-1}\sum_{b\in E}Y(b)^k=o(1)$. All monomials with $d>M$ are nonnegative and are supported, after the offset-zero row is removed, on $E$. Their total contribution is therefore $o(M)$, proving (4).

Both families of distributions in (4) are tight. On every weakly convergent common subsequence, the next-moment bounds allow passage to the limit for each fixed moment. The two limit laws consequently have identical moments. The $J$ law has a finite positive exponential moment by the bound above and $0\le Y\le X$, so its moments determine the law. Thus the limits agree. Since $C$ is bounded and continuous, $E_I C(\widetilde Y)-E_JC(Y)=o(1)$. Its Lipschitz constant is one, and (3) bounds the discarded levels. First letting $M\to\infty$ and then $D\to\infty$ bounds the excess in (2) by $o(M)$. Rounding proves the theorem.



## Two rational centers and the remaining obstruction

For $i=1,2$, suppose $s_i\ge1$ and $N_i\in\mathbb Z$ satisfy
$\max_{b\in I}|s_i b-N_i|\le M^{1+o(1)}$. If there exists $U=M^{o(1)}$ with
$$
\sum_{\substack{p\mid L,\ p>U\\p\nmid N_1,\ p\nmid N_2}}\frac1p=o(1),
$$
then $H(A,I)\le 2n+o(M)$. In particular, this gives the desired coefficient
two at any fixed positive density for intervals satisfying this hypothesis.

To see this, impose the prime-power constraints only for a set of primes
$\mathcal P\subseteq\{p:p\mid L\}$. The preceding proof still gives
$H_{\mathcal P}\le n+o(M)$ when (1) holds with the sum restricted to
$\mathcal P$. All omitted prime weights are zero in the linear program.
Assign every demanded prime dividing $N_1$ to the first set and all remaining
demanded primes to the second. The exceptional reciprocal mass in the second
set is exactly the sum in the hypothesis. For each of the two sets choose
a cover. Their union contains each individual cover, so it satisfies every
demanded prime-power count. Its cardinality is at most the sum of the two
cardinalities.

More precisely, for any fixed number of centers, write $n_i$ for the number
of elements of $A$ divisible by at least one prime assigned to center $i$.
In (2), restricting the demand to the assigned primes makes the contribution
from every other source zero. Replacing $n$ there by $n_i$ proves
$H(A,I)\le\sum_i n_i+o(M)$ whenever the reciprocal exceptions in every
assigned group have vanishing mass. Thus even more than two centers suffice
when the mean number of groups met by a source is at most $2+o(1)$ and
$n\ge\rho M$.

**A family outside these hypotheses.** Fix $M$ large. Take $A$ of size
$\lfloor M/4\rfloor$ containing $M$ and every prime in
$\mathcal P=(\sqrt M,M/2]\cap\{\text{primes}\}$. Such an $A\subseteq[2,M]$
exists since $|\mathcal P|=o(M)$. Choose a power of two $M\le q<2M$, and
choose a nonnegative integer $x$ such that $qx\equiv1\pmod{\prod_{p\in\mathcal P}p}$.
The inverse exists since the primes in $\mathcal P$ are odd. Let
$I=\{x+1,\ldots,x+M\}$.

For any proposed center of the stated height put $c=sx-N$. Then
$s=M^{o(1)}$, $|c|\le M^{1+o(1)}$, and $0<s<q$ eventually. Every
$p\in\mathcal P$ dividing $N$ also divides $s-qc$, since $qx\equiv1\pmod p$.
The integer $s-qc$ is nonzero because $s$ is strictly between $0$ and $q$.
Its absolute value is at most $M^{2+o(1)}$. Five distinct members of
$\mathcal P$ have product greater than $M^{5/2}$, so eventually at most four
members can divide $N$. Any fixed number of such centers therefore captures
only $o(1)$ of the reciprocal mass of $\mathcal P$. Its full reciprocal mass
tends to $\log 2$ by Mertens' theorem. The missing congruence condition fails
at the fixed density $1/4$. This calculation concerns the hypothesis of the
cover construction. It gives no lower bound above $2n$ for the example.

### The open comparison

For $0\le w_p\le1$ put $X_w(v)=\sum_{p\le M}w_p v_p(v)$ and
$(u)_+=\max(u,0)$. For positive intervals it would suffice to prove
$$
\sum_{v=1}^M(X_w(v)-2)_+
\le \sum_{b\in I}(X_w(b)-1)_+ + o(M)
$$
uniformly in the interval and in the prices. Indeed the source contributes
at most $2n+\sum_{v=1}^M(X_w(v)-2)_+$ to the dual objective. The right-hand
hinge then cancels this surplus and rounding costs $o(n)$ at fixed positive
density. No bound of this strength has been established for every remaining
price vector. [Reduction and previous cases](../../STATUS.md).

### Verification and scope

The companion file `Erdos708Checks.lean` was checked with Lean 4.30.0.
It proves the saturation and heavy-prime hinge inequalities over rational
inputs, the rational entropy and reciprocal-mass margins, and the modular obstruction's
integer identity and nonvanishing assertion. The estimates involving primes,
linear-program duality, moment convergence, and the passage to $o(M)$ are
proved in the text or drawn from the indicated repository proofs. The
unrestricted mixed-prime estimate needed for coefficient two is open.
