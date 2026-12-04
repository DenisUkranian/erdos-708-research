# Coefficient one for a source supported on few distinct primes

Let `s` be the number of distinct primes dividing at least one element of A. The primes may grow with M, and their multiplicities are unrestricted. All logarithms are natural.

**Theorem.** There is an absolute C such that for every admissible A and every window I of length M, and every $0<\delta\le1/4$,
\[
 \tau(A,I)\le \frac{n}{1-2\delta}
       +\left(\frac{C}{\delta}\log\frac{2}{\delta}\right)^{s+1}.
\]
In particular, for $s=o(\log n)$ we have $\tau\le(1+o(1))n$ uniformly in the shift and the primes. For fixed $s$ the bound is $\tau\le n+O_s(n^{1-1/(s+2)}\log(2n))$.

**Proof.** If the interval contains zero choose it; reflect negative intervals. Each prime power $p^j$ has at least $\lfloor M/p^j\rfloor$ multiples in the interval. Since the sources are distinct and lie in $[1,M]$, we have $\nu_p(I)\ge\nu_p(A)$. For each missing valuation unit add an unused multiple of that prime. The number of additions is at most the sum of the deficits.

At a tree node fix exact exponents $e_q$ for the primes $q$ already processed, whose set is $E$. Put $d=\prod_{q\in E}q^{e_q}$ and $H=M/d$. The source rows at the node are $du$ with $u\le H$ coprime to all primes in $E$. Start with $E$ empty. If any unprocessed $p>H^\delta$ remains, choose one by a fixed rule and branch on $e_p$. Since $p^{e_p}\le H$, there are at most $D=1+\lfloor1/\delta\rfloor$ possibilities, including zero alone when $H=1$. Drop empty nodes. Depth is at most $s$ and level $i$ has at most $D^i$ nodes. At each leaf the remaining primes are at most $H^\delta$. Its target set consists of $b=dv\in I$ with $v$ coprime to every prime in $E$. Different leaves have disjoint sets: their first branching prime has unequal exact exponents.

Write $N$ for the number of rows at a leaf and $r=s-|E|$. Distinct residual factors $u$ have distinct exponent vectors of length $r$ and sum at most $\log H/\log2$. Hence
\[
 N\le\binom{r+\lfloor\log H/\log 2\rfloor}{r}.
\]
In particular with $t=(\log H)/s$ we have $\log N\le s\log(e(1+t/\log2))$. Put
\[
 K=1000\,\delta^{-1}\log(2/\delta),\qquad T=2^{2s+4}(N+1).
\]
If $t\ge K$ then $\log T\le\delta\log H$. Indeed, for $s\ge1$ we have $\log T\le s[7\log2+1+\log(1+t/\log2)]\le s[7+\log(1+t)]$, using $7\log2+1+\log(1/\log2)<7$. For $t\ge K$ the difference $7+\log(1+t)-\delta t$ decreases. At $t=K$, putting $\ell=\log(2/\delta)\ge\log8$ gives $7+\log(1+K)\le7+\log(2000)+\log(1/\delta)+\log\ell\le15+2\ell<1000\ell$.

At such a leaf put $h_p=\lfloor\log(H/T)/\log p\rfloor$ for each remaining prime $p$. Then
\[
 h_p\log p \ge \log H-\log T-\log p\ge(1-2\delta)\log H>0.
\]
There are at least $2^{-|E|}H/p^{h_p}-2^{|E|}\ge2^{-s}T-2^s$ multiples of $dp^{h_p}$ in this target set. After division by $dp^{h_p}$ its window has length $H/p^{h_p}$. Inclusion–exclusion for coprimality to $\prod_{q\in E}q$ gives the main term as the length times $\prod_{q\in E}(1-1/q)\ge2^{-|E|}$ with absolute error at most $2^{|E|}$. Taking exponent zero gives at least $N$ points in the whole set, including when $r=0$.

Let $D_p=\sum_u\nu_p(u)$ over the $N$ rows. For each $p$ with $D_p>0$ select $\lceil D_p/h_p\rceil$ distinct multiples of $dp^{h_p}$. There are enough because $D_p/h_p\le N/(1-2\delta)\le2N$ and $2^{-s}T-2^s>2N+1$. Unite the selections for different primes and, if necessary, extend the union to size $N$ within the same set to pay for all copies of $d$. The number of chosen positions is at most
\[
 \max\{N,\textstyle\sum_{p:D_p>0}\lceil D_p/h_p\rceil\}
 \le N/(1-2\delta)+r,
\]
since $\sum D_p\log p=\sum\log u\le N\log H$. Each $p\notin E$ receives all demand from the $u$'s, and each $q\in E$ receives at least $Ne_q$. Selections at separate leaves are disjoint.

It remains to handle leaves with $\log H<Ks$. At depth $i=|E|$, their number of rows per leaf is at most
\[
 \binom{r+\lfloor Ks/\log 2\rfloor}{r}
 \le e^s (5K)^r,\qquad r=s-i .
\]
For $r\ge1$ use the binomial bound $(e(r+Ks/\log2)/r)^r$ and $(s/r)^r\le\exp(s/e)$. Here $e(1/\log2+1/K)<5$. For $r=0$ there is one row. Each row contains at most $i/\delta+Ks/\log2\le3Ks$ prime factors with multiplicity, since processed exponents are at most $1/\delta$ and $u\le H$. The total remaining valuation deficit is at most the sum of $\Omega(a)$ over these remaining rows. The repair described above uses at most
\[
 3Ks\sum_{i=0}^{s}D^i e^s(5K)^{s-i}
 \le 3Ks(s+1)e^s(5K)^s
\]
positions since $D\le5K$. At the other leaves, rounding costs at most $s\sum_{i=0}^s D^i\le s(s+1)D^s$. For $s\ge1$ the sum of the two errors is at most $(C_0 K)^{s+1}$ for an absolute $C_0$. This proves the theorem.

If $s=o(\log n)$, for fixed $\delta$ the additive term is $n^{o(1)}$. Take the limit superior in $n$ and then let $\delta\downarrow0$. For fixed $s$ choose $\delta=n^{-1/(s+2)}\log(2n)$ once $n$ is large. The constant one is optimal already for a single prime. Take $A=\{2^{m-n+1},\ldots,2^m\}$, $m=n^2$, $I=[1,2^m]$. Each position has exponent at most $m$ whereas the demand is $nm-n(n-1)/2>(n-1)m$. Thus $\tau=n$.

**Lower example for at least three fixed primes.** For each fixed $k\ge3$ and fixed $S=\{2,p_2,\ldots,p_k\}$, there is a sequence with support in $S$ such that
\[
 \tau(A,I)\ge n+c_S n^{1-1/(k-1)}.
\]
There are $\Theta_S((\log X)^{k-1})$ integers in $(X,2X]$ supported on $S$. Choose the exponents of $p_2,\ldots,p_k$ independently between zero and $\lfloor c_S\log X\rfloor$ with $c_S$ small enough that their product is at most $X$. A unique power of two places it in the interval. Bounding the $k-1$ exponents proves the reverse inequality. Take all $S$-smooth numbers from the more populated of $(X,\sqrt2 X]$ and $(\sqrt2 X,2X]$ as $A$. Then $n\asymp_S(\log X)^{k-1}$ and $a\ge M/\sqrt2$ for every source.

Set $x=\prod_{p\in S}p^{1+\lfloor\log_p M\rfloor}$ and choose a centered interval of $M$ integers, putting the extra point on one side for even $M$. For $0<|j|\le M/2$ and $p\in S$, $\nu_p(x)>\nu_p(j)$, so $\nu_p(x+j)=\nu_p(j)$. The $S$-smooth part of $x+j$ is at most $|j|\le M/2$ and $x\le M^k\prod_{p\in S}p$. For a cover of size $b\ge1$ it follows that
\[
 (M/\sqrt2)^n\le x(M/2)^{b-1}.
\]
Thus $b\ge n+(n\log\sqrt2-O_S(\log M))/\log(M/2)$, giving the claimed excess since $k\ge3$ and $n\asymp_S(\log M)^{k-1}$. Even for $S=\{2,3,5\}$, a bounded additive error is impossible.

**Sharper upper bound for a fixed support.** For fixed $S$ with $k=|S|\ge2$ and $P=\max S$ we have
\[
 \tau(A,I)\le n+O_S\!\left(n^{1-1/(k-1)}(\log(2n))^{1+1/(k-1)}\right).
\]
Set $L=\log M$, $T=\log(3nP)$. There are at most $(1+\log_2 M)^k$ rows, so $T=o(L)$. For $p\in S$ put $h_p=\lfloor\log(M/(3n))/\log p\rfloor$; then $h_p\log p\ge L-T$. The interval has at least $3n$ multiples of $p^{h_p}$ and $\lceil\nu_p(A)/h_p\rceil\le2n+1$ when $L\ge2T$. Unite the chosen multiples for all primes to obtain
\[
 \tau\le k+\frac{nL-\sum_{a\in A}\log(M/a)}{L-T}.
\]
For $u\ge1$ the interval $(M e^{-u},M]$ has at most $C_k(1+u)(1+L)^{k-1}$ integers supported on $S$: fix $k-1$ exponents, leaving one in an interval of length at most $u/\log2$. If $n\ge2C_k(1+2T)(1+L)^{k-1}$, at least half the rows satisfy $\log(M/a)\ge2T$, whence $\tau\le n+k$. Otherwise $L\gg_S(n/\log(2n))^{1/(k-1)}$ for sufficiently large $n$. Substitute in the previous inequality and use $T=O_S(\log(2n))$. For $k=3$ the resulting $O_S(\sqrt n\log^{3/2}(2n))$ upper error agrees with the lower example up to a logarithmic factor.
