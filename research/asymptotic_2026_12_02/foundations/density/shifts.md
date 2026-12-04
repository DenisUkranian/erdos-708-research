## Shifts admitting coefficient one

Let $A\subseteq[2,M]$ with $|A|=n\ge\rho_0M$ for a constant $\rho_0>0$. Put $M=\max A$, $L=\operatorname{lcm}(A)$ and $I=[x+1,x+M]\cap\mathbb Z$. Suppose that for some $N\in L\mathbb Z$,
\[
\max_{b\in I}|b-N|\le M^{1+o(1)},
\]
Then $\tau(A,I)\le n+o(n)$. Uniformity means convergence along every sequence satisfying the hypotheses. The constant $1$ is sharp at each limiting density $0<\rho\le1$: for $A=[M-n+1,M],\ I=[1,M],\ n\le M-1$, the largest product of $n-1$ elements of $I$ is smaller than $\prod A$.

**Linear program.** An interval containing $0$ admits the cover $B=\{0\}$. Otherwise put $v_p(b)=v_p(|b|)$, $J=[1,M]$ and $d_p=\sum_{a\in A}v_p(a)$. The covering relaxation minimizes $\sum_{b\in I}t_b$ subject to $0\le t_b\le1$ and $\sum_{b\in I}v_p(b)t_b\ge d_p$. It is feasible because the number of multiples of $p^j$ in $I$ is at least $\lfloor M/p^j\rfloor$. An optimal vertex has at most $\pi(M)$ fractional coordinates, since otherwise the submatrix of fractional columns would have a nonzero null vector. Rounding upwards costs $\le\pi(M)=o(M)$. The dual optimum is the maximum of
\[
\Phi(z)=\sum_{a\in A}X(a)-\sum_{b\in I}(X(b)-1)_+,\qquad X(v)=\sum_{p\mid L}z_pv_p(v),\quad z_p\ge0.
\]
We can take $z_p\le1$. When a larger price is lowered to $1$, the load at every multiple of $p$ remains at least one throughout the change of $X(b)$. The change in $\Phi$ is therefore nonnegative by $\sum_Iv_p(b)\ge d_p$. Put $\mu=\sum_{p\mid L}z_p/(p-1)$.

**Bounding prices.** For every optimum $\Phi\ge0$ and
\[
\Phi\le M+\sum_A X-\sum_I X\le M-\sum_{J\setminus A}X.
\]
If $n/M\le1-\epsilon$ then $\mu\ll_\epsilon1$. Indeed, for $U$ uniformly distributed on $J$,
\[
\mu-o(1)\le\mathbb EX(U)\le\mu,\qquad \mathbb EX(U)^2\le \mu^2+2\mu.
\]
For the first inequality the first-power rounding error is at most $\pi(M)/M$, that for higher powers through $M$ is $O(M^{-1/2}\log M)$, and the tail $\sum_{p\le M}\sum_{p^j>M}p^{-j}$ is $O(M^{-1/2})$. For $p\le\sqrt M$ the tail per prime is $\le 2/M$, while for larger $p$ use $\sum_{m>\sqrt M}2/m^2$. For the second moment compare with independent geometric variables $V_p$ satisfying $\Pr(V_p\ge j)=p^{-j}$. The mean of a product of divisibility indicators is at most the reciprocal of their least common multiple, with equality in the independent model. The variance there is $\sum z_p^2p/(p-1)^2\le2\mu$. Hence $\mathbb E(X(U)-\mu)^2\le (2+o(1))\mu$. On the other hand $\mathbb E1_{U\notin A}X(U)\le1$. Cauchy–Schwarz gives $\epsilon\mu\le1+O(\sqrt\mu)$ as claimed. If $n/M\to1$ along a subsequence, take all of $I$. Thus it suffices below to consider bounded $\mu$.

For some absolute $0<c<\log2$ we also have $\mathbb E e^{cX(U)}\le \exp(C_c\mu)$. The expansion of $e^{c z_p v_p(v)}$ as $1+\sum_{j\ge1}(e^{cz_pj}-e^{cz_p(j-1)})1_{p^j\mid v}$ has nonnegative coefficients. Its expectation on $J$ is bounded by the product of the independent expectations, each of which equals $(p-1)/(p-e^{cz_p})=1+O_c(z_p/(p-1))$.

**Comparison of the local distributions.** Put $T=\max(M,\max_I |b-N|)$, $R=\max(2,T/M)=M^{o(1)}$ and $\nu_p=v_p(L)$. Define the load
\[
Y(v)=\sum_{p\mid L}z_p\min(v_p(v),\nu_p)\quad(v\ne0),\qquad Y(0)=0.
\]
On $A$ we have $Y=X$. On $I$ we have $X(b)\ge Y(b-N)$, because for $j\le\nu_p$ the divisibility conditions $p^j\mid b$ and $p^j\mid(b-N)$ coincide when $b\ne N$. For an integer $D\ge1$ replace the upper bound $\nu_p$ by $\min(D,\nu_p)$ and call this load $Y_D$. For each fixed $k,D\ge1$ we claim
\[
\frac1M\sum_{b\in I}Y_D(b-N)^k-\frac1M\sum_{v\in J}Y_D(v)^k=o(1). \tag{1}
\]

In the expansion of the $k$th power each term gives an ordered tuple of $k$ prime powers $p^e$ with $e\le D$. Their lcm $d$ satisfies $\omega(d)\le k$. The total coefficient of each $d$ is at most $(kD)^k$: its prime bases must divide $d$, and $0\le z_p\le1$. Omit $0$ from the shifted-interval counts. For $d\le M$ the number of multiples differs from $\lfloor M/d\rfloor$ by at most $2$. There are $o_k(M)$ moduli $d\le M$ with $\omega(d)\le k$. For example, the number of prime divisors of a uniform $d\in J$ satisfying $p\le M^{1/3}$ has mean $\sum_{p\le M^{1/3}}1/p+o(1)\to\infty$ and variance $\le\sum1/p+o(1)$ by counting multiples of pairs. Apply Chebyshev. This gives total normalized error $o_{k,D}(1)$ for $d\le M$.

For $d>M$ a term occurs only at nonzero offsets $t=b-N$ of the form $|t|=dh$, where $h\le R$. Such $t$ have at most $k$ distinct prime divisors $>R$. The set $E$ of nonzero offsets with this property has $o(M)$ elements. The count of distinct divisors $p\in(R,M^{1/3}]$ has mean $\lambda+o(1)$ and variance $\le \lambda+o(1)$ over the offsets, where $\lambda=\sum_{R<p\le M^{1/3}}1/p\to\infty$ by Mertens’ theorem. Assign $0$ to the zero offset in these counts. The error per pair is $O(1/M)$ and the number of pairs is $O(M^{2/3})$. On $E$ we have $Y_D(t)\le kD+W(t)$, where $W$ is the contribution of $p\le R$ to $Y_D$. For fixed $h$ all least common multiples in the expansion of $W^h$ are $\le R^{hD}=M^{o(1)}$. Comparing counts against $J$ gives normalized error $o(1)$ since each coefficient is $\le(hD)^h$. Hence the mean of $W^{2k}$ over the offsets is bounded by the exponential estimate on $J$. Cauchy–Schwarz gives $M^{-1}\sum_{t\in E}Y_D(t)^k=o(1)$, which bounds all remaining terms with $d>M$ by nonnegativity and proves (1).

Equation (1) also gives equality up to $o(1)$ for the means of $(Y_D-1)_+$. Consider the two marginal distributions on the nonnegative half-line. Their bounded second moments give a subsequence along which both converge weakly. For each $k$ the bounded $(k+1)$th moments and (1) identify all limiting moments. The first limiting distribution has a finite exponential moment as shown above and is determined by its moments. The second-moment bounds permit passage to the limit for the continuous function $(s-1)_+$ of linear growth. This proves the stated uniformity for fixed $D$.

Finally the mean truncation error $Y-Y_D$ on both intervals is at most
\[
\sum_{p}\sum_{j>D}p^{-j}+O\bigl(M^{-1}T^{1/(D+1)}\log(2T)\bigr)\ll 2^{-D}+o_D(1).
\]
Indeed, for each pair $p^j\le T$ there are at most $M/p^j+1$ nonzero multiples, and at most $T^{1/(D+1)}\log_2 T$ pairs with $j>D$. Bound the infinite sum by summing over all integers $m\ge2$ rather than just primes. The function $(s-1)_+$ is $1$-Lipschitz. Taking $D\to\infty$ gives
\[
\sum_{b\in I}(Y(b-N)-1)_+=\sum_{v\in J}(Y(v)-1)_++o(M).
\]
Thus $\Phi\le\sum_A X-\sum_J(Y-1)_++o(M)\le n+o(M)$ since $Y=X$ on $A$. Rounding proves the result.

**Corollary.** For every $\rho_0>0$ and $\eta>0$ there exists $\delta>0$ such that for all sufficiently large $M$, conditions $n\ge\rho_0M$ and $\min_{N\in L\mathbb Z}\max_I|b-N|\le M^{1+\delta}$ imply $\tau\le(1+\eta)n$. Otherwise choose successive $\delta=1/j$ to obtain a sequence contradicting the theorem. In particular the exact inequality $\tau\le2n$ holds here.

**Rational centers.** The theorem and corollary also hold if there exist an integer $s\ge1$ coprime to $L$ and a multiple $N\in L\mathbb Z$ satisfying $T=\max(M,\max_{b\in I}|sb-N|)\le M^{1+o(1)}$. Use offsets $t=sb-N$. For each modulus $d$ in the load expansion we have $(s,d)=1$. The number of nonzero offsets divisible by $d$ still differs from $M/d$ by $O(1)$, and $X(b)\ge Y(sb-N)$. To show that $E$ is small, use the primes $\max(R,s)<p\le M^{1/3}$. They are coprime to the step and their reciprocal sum diverges since $s\le2T/(M-1)=M^{o(1)}$. If $|t|=dh$ and $d>M$, the number of prime divisors $>R$ is still at most $k$. This suffices for $Y_D\le kD+W$ on the exceptional set defined using all primes $>R$. As above omit the zero offset. The remaining estimates are unchanged.

**Simultaneous prime-power levels.** Let $H(A,I)$ be the minimum size of $B\subseteq I$ satisfying $\#\{b\in B:p^j\mid b\}\ge d_{p,j}:=\#\{a\in A:p^j\mid a\}$ for every $p\mid L$ and $1\le j\le\nu_p$. Then $\tau\le H$, and the theorem, corollary and rational-center variant all give the stronger $H\le n+o(n)$. If $0\in I$ we count $0$ as a multiple of all prime powers and include it in the argument.

The relaxation now has rows given by the divisibility indicators $1_{p^j\mid b}$. Counts of multiples give feasibility. There are $\le\pi(M)+O(\sqrt M\log M)=o(M)$ rows and the rounding cost remains $o(M)$. The dual objective has the same form with load
\[
X(v)=\sum_{p\mid L}F_p(v),\qquad F_p(v)=\sum_{1\le j\le\nu_p}w_{p,j}1_{p^j\mid v},\qquad w_{p,j}\ge0.
\]
In particular, at $v=0$ set $F_p(0)=\sum_j w_{p,j}$. We may require $\sum_j w_{p,j}\le1$ for each $p$: at the first index $j_0$ where the cumulative weight reaches $1$, truncate the total to $1$ and set later increments to zero. Every changed level affects only multiples of $p^{j_0}$ where the resulting load remains at least $1$. Lowering a coefficient $w_{p,j}$ by $e_j\ge0$ changes the dual objective by $e_j(\#\{b\in I:p^j\mid b\}-d_{p,j})\ge0$. Sum this over the modified levels.

Put $\mu=\sum_{p,j}w_{p,j}p^{-j}$. The mean on $J$ differs from $\mu$ by $o(1)$, by counting rows with error $1/M$ per row. Comparison with independent geometric $V_p$ as above gives $\mathbb E_JX^2\le\mu^2+\mu$ since $0\le F_p\le1$. For each fixed $c>0$ we have $\mathbb E_Je^{cX}\le \exp((e^c-1)\mu)$. Expand $e^{cF_p}$ into nested divisibility indicators with nonnegative increments and use $e^{ct}\le1+(e^c-1)t$ on $[0,1]$ in the independent model. As before $\sum_I X\ge\sum_J X$ and, when $n/M\le1-\epsilon$, this bounds $\mu$ at the dual optimum.

In (1) use $Y_D(t)=\sum_{p,j\le D}w_{p,j}1_{p^j\mid t}$ with the range for each $p$ given by $1\le j\le\min(D,\nu_p)$, setting $Y_D(0)=0$ at zero. Removing the cutoff gives $Y(t)=X(t)$ for $t\ne0$ and $Y(0)=0$. For $t=sb-N$ we have $X(b)\ge Y(t)$, with equality when $t\ne0$, including $b=0$. The estimates for the coefficients, the exceptional-set density and the level tails still apply because $0\le w_{p,j}\le1$. On exceptional rows we even have $Y_D(t)\le k+W(t)$. Thus $\sum_I(X(b)-1)_+\ge\sum_J(X(v)-1)_++o(M)$, giving $H\le n+o(n)$ after rounding. The upper-interval example proves sharpness also for $H$.
