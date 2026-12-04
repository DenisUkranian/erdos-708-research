## Sources with few interval components

Let $A\subseteq[2,M]$ be the union of $K=o(M)$ disjoint integer intervals with $M=\max A$ and $|A|=n\ge\rho_0 M$, where $\rho_0>0$ is fixed. Uniformly for every interval $I$ of $M$ consecutive integers,
\[
\tau(A,I)\le n+o(n).
\]
The constant $1$ is sharp even for $K=1$ at every limiting density, by taking the upper interval $A=[M-n+1,M]$ and $I=[1,M]$.

**Proof.** Use the dual program and price bound from the shift theorem. The cases $0\in I$ or $n/M\to1$ are immediate. Passing to a subsequence, we may assume $n/M\le1-\epsilon$, $\Phi\ge0$ and $\mu=\sum_{p\mid L} z_p/(p-1)\ll_\epsilon1$. We have $X(v)=\sum_{p\mid L}z_pv_p(v)$, $z_p\in[0,1]$ and $M^{-1}\sum_{[1,M]}X(v)^2\ll_\epsilon 1$.

We claim that
\[
\sum_{a\in A}X(a)=\mu n+o(M). \tag{2}
\]
For fixed $c>0$ and all integers $D$ satisfying $cM\le D\le M$, the mean of $X$ on $[D,2D)$ equals $\mu+o_c(1)$ uniformly in the weights. Count multiples with error $O(1/D)$ per prime power $\le2D$, use $\pi(2D)=o(D)$, and estimate the tail $p^j>2D$. In the tail, primes $2D<p\le M$ contribute $o_c(1)$ because $\sum_{2D<p\le M}1/(p-1)\le\pi(M)/(2D-1)=o_c(1)$. Higher powers with $j\ge2$ contribute $O_c(M^{-1/2})$ by the same count as in the shift theorem. The block second moment is uniformly bounded. Comparison with independent geometric valuations on $[1,2D]$ gives $\mathbb EX^2\le\mu^2+2\mu$, and restricting to the block costs a factor $2$.

Fix $u>0$ and put $f(v)=e^{-uX(v)}$. This is a completely multiplicative function on the positive integers with values in $[0,1]$. The weights may depend on $M$. Theorem 1 of K. Matomäki and M. Radziwiłł, *Multiplicative functions in short intervals*, Ann. of Math. 183 (2016), 1015–1056 (https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf), implies uniformly over such $f$, for $H\to\infty$ and $H=o(D)$,
\[
\frac1D\sum_{D\le v<2D}\left|\frac1H\sum_{h=1}^Hf(v+h)-\frac1D\sum_{D\le v<2D}f(v)\right|=o(1). \tag{3}
\]
First fix the error threshold, take the limit in $H,D$ and then send the threshold to zero. Boundedness $|f|\le1$ gives the $L^1$ version. For integral $D,H$, replacing real starting points by integers changes the long average by $O(1/D)$, and the short sums are constant on half-open unit intervals.

Choose an integer $H\to\infty$ with $(K+1)H=o(M)$, for example $H=\lfloor (M/(K+1))^{1/2}\rfloor$. For $S=A\cap[D,2D)$ and $1\le h\le H$ the symmetric difference between $S$ and $S+h$ has size $\le 2Kh$. Thus the mean of the translated sums of $\sum_{v\in S} f(v+h)$ differs from $\sum_{v\in S}f(v)$ by $o(M)$. By (3), for every $D\asymp M$,
\[
\sum_{v\in S} f(v)=\frac{|S|}{D}\sum_{D\le v<2D}f(v)+o(M).
\]
Using $0\le t-(1-e^{-ut})/u\le ut^2/2$ for $t\ge0$ and the bounded second moments, the error on replacing $f$ with $X$ in the last formula is at most $O_\epsilon(uD)+o_{u}(M)$, where the last implied constant may depend on $D/M$. Substituting the block mean of $X$ gives $\sum_S X=\mu |S|+O_\epsilon(uD)+o_u(M)$.

Divide $[1,M]$ into finitely many such blocks, omitting an initial interval of length $O(2^{-j}M)$ for fixed $j$. Rounding the endpoints changes $O(j)$ terms, each $O(\log M)$. The omitted interval contributes $O_\epsilon(2^{-j/2}M)$ by Cauchy–Schwarz. Take $M\to\infty$ first, then $u\downarrow0$ and $j\to\infty$. This proves (2).

For $\rho=n/M$ and any $s\ge0$ we have $(s-1)_+\ge\rho(s-1)$. Also $\sum_I X\ge\sum_{[1,M]}X=M(\mu-o(1))$. Substituting (2) gives
\[
\Phi(z)\le\mu n+o(M)-\rho(\mu M-M-o(M))=n+o(M).
\]
Rounding costs $\pi(M)=o(n)$, as required.

**Converse.** For every $\rho_0,\eta>0$ there are $c>0$ and $M_0$ such that $n\ge\rho_0M$, $M\ge M_0$ and $\tau(A,I)>(1+\eta)n$ imply $K\ge cM$. Otherwise take a sequence of counterexamples with $K/M\to0$. In particular, a violation of $\tau(A,I)>2n$ at fixed positive density requires linearly many components.

**All divisibility levels.** The bound $n+o(n)$ for $K=o(M)$ also holds for $H$, which requires enough multiples of each prime power simultaneously. By the last part of the shift theorem, under $\Phi\ge0$ and $n/M\le1-\epsilon$ we have $X(v)=\sum_{p,j}w_{p,j}1_{p^j\mid v}$, $w_{p,j}\ge0$, $\sum_j w_{p,j}\le1$, $\mu=\sum w_{p,j}/p^j=O_\epsilon(1)$ and $\mathbb E_JX^2\le\mu^2+\mu$. On positive $v$ the function $e^{-uX(v)}$ is multiplicative on coprime arguments and takes values in $[0,1]$, as required by the Matomäki–Radziwiłł theorem. On each block $[D,2D)$ with $D\asymp M$ its load has mean $X=\mu+o(1)$, from the error $1/D$ per level. Its second moment is bounded by comparison with independent variables on the prefix $[1,2D]$. Thus (2) and the dual comparison hold as before. If $0\in I$, count zero as a multiple of each prime power. The number of fractional coordinates to round is $o(M)$ as in the shift theorem.
