## Positive density alone does not imply coefficient one

Set $P=\{p:M^{1/3}<p\le\sqrt M\}$, $Q=\prod_{p\in P}p$ and $\lambda=\log(3/2)$. Let $A$ consist of all $m\le M$ divisible by two distinct primes from $P$, adding $M$ if necessary. Then
\[
\frac{n}{M}\longrightarrow\frac{\lambda^2}{2},\qquad
\liminf_{M\to\infty}\frac{\sup_I\tau(A,I)}{n}\ \ge\ 2-\frac{2(\lambda-1+e^{-\lambda})}{\lambda^2}=1.12249\ldots .
\]

Indeed all distinct pairs satisfy $pq\le M$, and three primes from $P$ have product $>M$. Hence
\[
n=\sum_{p<q\in P}\left\lfloor\frac M{pq}\right\rfloor+O(1)=M\frac{\lambda^2}{2}+o(M).
\]
Here the rounding error is $O(\pi(\sqrt M)^2)=o(M)$, Mertens' theorem gives $\sum_{p\in P}1/p=\lambda+o(1)$, and $\sum_{p\in P}p^{-2}=o(1)$.

Put $X(b)=\sum_{p\in P}v_p(b)$. With $x\in\{0,\ldots,Q-1\}$ uniform, the Chinese remainder theorem gives $\Pr(X(x+t)\ge1)=1-\prod_{p\in P}(1-1/p)=1-e^{-\lambda}+o(1)$ for each fixed $1\le t\le M$. Also $\mathbb E X(x+t)\le\lambda+o(1)$ uniformly in $t$. Indeed first powers give $\sum 1/p$ exactly. For the remaining powers count $p^j\le Q+M$ with upper bound $1/p^j+1/Q$ per level. The sum $\sum_p\sum_{j\ge2}p^{-j}=o(1)$ runs over $p\in P$, and $|P|\log_2(Q+M)/Q=o(1)$, for instance by the prime number theorem $\log Q\sim\sqrt M$. Since $X$ is integer-valued we have $\mathbb E(X(x+t)-1)_+\le\lambda-1+e^{-\lambda}+o(1)$. Choose the smallest $x\in[0,Q)$ minimizing $\sum_{t=1}^M (X(x+t)-1)_+$ and put $I=[x+1,x+M]$. The sum on $I$ is at most $M(\lambda-1+e^{-\lambda}+o(1))$. On $A$ we have $\sum_A X\ge2n-2$. For every admissible $B\subseteq I$,
\[
2n-2\le\sum_A X\le\sum_B X\le |B|+\sum_I(X-1)_+.
\]
Substitution proves the estimate.
