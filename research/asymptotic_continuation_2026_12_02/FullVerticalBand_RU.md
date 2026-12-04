# Exact cover when the second-largest prime lies between $M^{0.33}$ and $M^{0.34}$

**Theorem.** Let $M$ be sufficiently large. Suppose the largest two prime factors of each $a\in A\subseteq[2,M]\cap\mathbb Z$ satisfy
$$
 M^{0.33}<p<M^{0.34},\qquad q\ge M^{0.34},
$$
Then $\tau(A,I)\le2|A|$ for every interval $I$ of $M$ consecutive integers. The cofactor $a/(pq)$ is arbitrary. All permitted rows may be mixed at any density. There is no upper restriction on $q$ beyond feasibility. Here $p^2q>M$, so the two distinguished primes are distinct and occur to exponent one.

## 1. Primary positions

We may take $I$ positive by reflecting a negative interval or choosing zero when available. Let $P$ denote the primes in $(M^{0.33},M^{0.34})$, put $Y=M^{0.12}$, and let $k=a/(pq)<M^{0.33}$. Call a row smooth if $k$ is $Y$-smooth. On other rows take the largest prime $r\mid k$ and write $k=rh$, with $M^{0.12}<r<M^{0.33}$ and $h\le M^{0.21}$. Denote the indicated range for $r$ by $R$, and that for $[M^{0.34},M^{0.55}]$ on $q$ nonsmooth rows by $Q$, since $p r>M^{0.45}$. Mertens' theorem gives the following reciprocal masses:
$$
 \lambda_P<0.03,\qquad \lambda_R<1.02,\qquad \lambda_Q<0.482.
 \tag{1}
$$
The reciprocal mass from $M^{0.12}$ to $M^{0.25}$ is less than $0.74$, and that from $M^{0.34}$ to $M^{0.42}$ is less than $0.22$. The strict bounds for the logarithms are checked by series in Lean.

In each interval of length $X$ use the linear sieve with level $D=X/(\log M)^4$. The count for each modulus incurs error $O(1)$, so the sum of remainders is $O(D)=o(X/\log M)$. The parameter $\log D/\log z$ differs from $\log X/\log z$ by $o(1)$ when the cutoff exponent $z$ is bounded away from zero. After dividing by a prime, choose the sieve level in the same way for the shorter window.

**Smooth rows.** For each $k$ use positions with exact $Y$-smooth part $k$ and mark $p$ within that set. Dividing the multiples of $kp$ by $kp$ requires avoiding primes $\le Y$ in a window of length $X=M/(kp)\ge M^{0.34}$. The lower linear sieve supplies at least $(2\log(11/6)-o(1))X/\log X>\pi(X)$ positions. Its parameter is $s=\log X/\log Y\ge17/6$, and the normalized lower sieve function equals $2\log(s-1)/s$ on $[2,4]$ and is nondecreasing. For fixed $k,p$, a source row is determined by its prime $q\le X$, so this set of positions meets demand. For the entire set with $X=M/k$ the same lower bound holds, and the number of sources is at most $\sum_{p\in P,\,p\le\sqrt X}\pi(X/p)\le(2\lambda_P+o(1))X/\log X$ by the prime number theorem. Distinct $k$ give disjoint sets of positions.

For each $p$ choose enough distinct positions in its set, take the union over $p$ and augment the profile until its size equals the number of sources. If two labels used the same position they supply distinct prime units. Each chosen position pays for one copy of $k$ and one unit of each $p$ for which it was selected. This yields exactly $n_s$ positions for the smooth rows.

**Nonsmooth rows.** For each $h$ use the exact $M^{0.21}$-smooth profile and exclude every prime of $P$ from target positions. Mark $q$. Dividing the multiples of $hq$ by $hq$ requires excluding the small primes and $P$ in a window of length $X=M/(h q)\ge p r\ge M^{0.45}$. Put $x=\log_M X$, $z=0.21$. The lower sieve for small primes gives factor $e^{-\gamma}f(x/z)/z$ in units of $X/\log M$. For $p'\in P$ of exponent $v=\log_M p'$, the number of excluded $M^z$-rough multiples is at most
$$
 \left(\max\left(\frac2{x-v},\frac2{3z}\right)+o(1)\right)\frac{X}{p'\log M}.
 \tag{2}
$$
After division by $p'$ apply the upper sieve with cutoff $\min(M^z,(X/p')^{0.99})$. If the sieve parameter is at most $3$, the normalized upper function $2/s$ gives the first term. Otherwise the cutoff is $M^z$, and monotonicity of the upper function gives the second term. Errors are uniform since window lengths and cutoffs grow as positive powers of $M$ and the error for each divisor count is at most one.

For $0.45\le x\le0.46$, Mertens' theorem and partial summation give the following upper factor for all exclusions:
$$
 \int_{0.33}^{0.34}\frac{2\,dv}{v(x-v)}+o(1)
 =\frac2x\log\frac{0.34(x-0.33)}{0.33(x-0.34)}+o(1).
$$
Indeed, the dominant term in (2) on this range is $2/(x-v)$. For fixed $h,q$, source demand is determined by a pair $p,r$ with $p r\le X$. The prime number theorem and Mertens' theorem bound the demand above by
$$
 \left(\int_{0.33}^{x-0.12}\frac{dv}{v(x-v)}+o(1)\right)\frac X{\log M}
 =\left(\frac1x\log\frac{(x-0.12)(x-0.33)}{0.33\cdot0.12}+o(1)\right)\frac X{\log M}.
$$
For these $x$, subtracting the two upper bounds from the target lower bound $\tfrac2x\log(x/0.21-1)$ leaves a uniform positive margin. Multiply by $x$, exponentiate and clear denominators. The sign becomes that of the polynomial
$$
 (0.33)^3(0.12)(x-0.21)^2(x-0.34)^2
 -(0.21)^2(0.34)^2(x-0.12)(x-0.33)^3.
$$
For $x=0.45+0.01t$ the positive-degree coefficients are negative, and its value at $t=1$ is $91402299/1250000000000000>0$. It is therefore positive on $0\le t\le1$, also checked in Lean. Compact integration domains and denominators bounded away from zero give uniformity in the applications of Mertens' theorem.

For $x\ge0.46$ the normalized lower function is nondecreasing, and the upper factor in (2) is nonincreasing. Evaluate their difference at $0.46$. The resulting lower bound in units of $X/\log M$ is at least
$$
 \frac2{0.46}\log\frac{4950}{4641}-o(1)>0.25.
$$
The last step follows from $\log(1+t)\ge t-t^2/2$ for $t=309/4641$. The demand is at most $(\lambda_P/0.12+o(1))X/\log M$, giving a strict margin by (1). This proves capacity for all required marked sets. For the full set, $X=M/h\ge M^{0.79}>M^{0.46}$, and hence the target factor also exceeds $0.25$. The full demand is at most $(\lambda_P\lambda_Q/0.12+o(1))X/\log M$ by summing over $q$, which is covered as well.

Unite the selections for labels $q$ and augment each $h$-set to its number of rows. The resulting $n_r$ primary positions cover all $hq$. They have no prime from $P$ and their $Y$-smooth part is at most $M^{0.21}$. To separate these positions from the smooth primary positions, modify the smooth selection only in profiles $k\le M^{0.21}$. In these profiles, for fixed $p$ choose multiples of $kp$ and exclude every other prime from $P$. After division by $kp$ the window has length $X\ge M^{0.45}$. The small sieve to $M^{0.12}$ leaves at least $(0.5/0.12-o(1))X/\log M$ since $e^{-\gamma}f(0.45/0.12)=(8/15)\log(11/4)>0.5$. As in (2), excluding the other primes from $P$ costs at most $(2\lambda_P/0.11+o(1))X/\log M$. The remainder exceeds $\pi(X)\le(1/0.45+o(1))X/\log M$. Thus the small smooth profiles have enough positions in disjoint marked sets, all with a divisor from $P$. For the large smooth profiles $k>M^{0.21}$, the size of the $Y$-smooth part separates the smooth and nonsmooth positions. The two primary families are therefore disjoint.

## 2. Matching pairs by Hall's theorem

Each nonsmooth row requires a multiple of $pr$. Restrict it to positions with exactly one prime base in $P$, namely $p$. Candidates for different $p$ are disjoint. Fix $p$ and put $H=M/p$. Each occupied $r$ satisfies $pr\le M^{0.66}$ because the source already contains $q\ge M^{0.34}$. The candidate set for $r$ has size
$$
 \ge H/r-1-\sum_{p'\in P\setminus\{p\}}(H/(rp')+1)
 \ge(1-\lambda_P-o(1))H/r.
$$
The error is uniform since $H/r\ge M^{0.34}$ and $|P|=O(M^{0.34}/\log M)$. Distinct occupied $r,r'$ have intersection at most $(1+o(1))H/(rr')$: from $pr,pr'\le M^{0.66}$ we obtain $H/(rr')\ge p/M^{0.32}>M^{0.01}$. The diagonal terms sum to at most $(1+o(1))H/r$.

For any subset of the rows with the same $p$, let $R'$ be the set of their labels $r$ and put $L=\sum_{r\in R'}1/r$. If $D(b)$ is the number of sets from $R'$ containing position $b$, we obtain $\sum D\ge(1-\lambda_P-o(1))HL$ and $\sum D^2\le(1+o(1))H(L+L^2)$. By Cauchy–Schwarz the union contains at least
$$
 \left(\frac{(1-\lambda_P)^2}{1+L}-o(1)\right)H L.
 \tag{3}
$$
The errors remain uniform after division by $HL$, as each count has relative error bounds.

For fixed $r$ the source demand is at most $\lambda_Q H/r$ by summing $\lfloor M/(p r q)\rfloor$ over $q$. If $L\le0.90$, (3) exceeds this upper bound by $(1-0.03)^2/(1+0.90)>0.482$. If $L>0.90$, the labels $r\le M^{0.25}$ have mass below $0.74$. When $r>M^{0.25}$, we must have $q\le M^{0.42}$, reducing the demand coefficient to $0.22$ by (1). The demand from the entire subset is therefore at most
$$
 HL\left(0.22+(0.482-0.22)\frac{0.74}{0.90}\right).
$$
This is below the lower coefficient $(1-0.03)^2/(1+1.02)$ in (3). Hall's condition holds for every subset of rows, and each nonsmooth row can be assigned a distinct position covering its $pr$. The assignments for distinct $p$ are disjoint, giving $n_r$ positions in total.

## 3. Overlap and completion

Pair positions cannot coincide with nonsmooth primary positions. Each pair position has a prime base from $P$, while the nonsmooth primary positions have none. Pair positions may coincide with smooth primary positions. At a coincidence the smooth assignment accounts for its $Y$-smooth part and marked $p$ from $P$, whereas the pair assignment accounts for two primes above $Y$, one in $P$. A pair position has exactly one prime base in $P$, so at most one unit of valuation can be lost. With $s$ coincidences the number of distinct positions is $n_s+2n_r-s$. The remaining valuation deficit is at most $n_s+s$, including the unpaid $q$ of the smooth rows.

The full interval has at least as many multiples of each prime power as $[1,M]$. Each positive valuation deficit can thus be reduced by at least one by adding an unused multiple. At most $n_s+s$ additions suffice, bringing the total to at most $2(n_s+n_r)$. □

The transition polynomial, rational sieve and pair bounds, and finite overlap count are checked in `FullVerticalBand.lean`. The analytic proof uses the [Rosser–Iwaniec linear sieve](https://www.notzeb.com/phd-thesis.pdf#page=102), Mertens' theorem, the prime number theorem, and Hall's theorem.
