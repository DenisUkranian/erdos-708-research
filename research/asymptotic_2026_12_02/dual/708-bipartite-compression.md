# A saving for a complete bipartite family of large primes

**Theorem.** Let $P$ be any set of primes in $[M^{0.30},M^{0.31}]$, $Q$ any set of primes in $[M^{0.48},M^{0.49}]$ and $A$ the set of integers $a\le M$ divisible by a product $pq$ with $p\in P$ and $q\in Q$. Write $n=|A|$, $x=\sum_{p\in P}1/p$, $y=\sum_{q\in Q}1/q$ and $\rho=xy$. For every fixed $\rho_0>0$, when $\rho\ge\rho_0$, uniformly over the families and over intervals $I$ of $M$ consecutive integers,
$$
 \tau(A,I)\le 2n-\tfrac1{10}\rho^2 M+o_{\rho_0}(M).
$$
The construction covers every prime-power level. Since $n=(\rho+o(1))M$ the saving relative to $2n$ is linear. In these ranges three primes from $P$, two primes from $Q$ and any mixed product $pq$ are admissible. Two primes from $P$ and one from $Q$ have product greater than $M$. Assigning every pair with the same $q$ to a separate position can therefore incur a linear deficit.

**Source multiplicities.** At these exponents every $a\in A$ has exactly one prime factor from $P$ and one from $Q$, both with exponent one. All products $pq$ are at most $M$. Let $m_r$ count the source rows divisible by $r$. Then
$$
 n=\sum_{p,q}\lfloor M/(pq)\rfloor=\rho M+o(M),\qquad
 \sum_{p\in P}m_p=\sum_{q\in Q}m_q=n.
$$
The total rounding error is at most $|P||Q|\le M^{0.8}$. Also $m_p\le yM/p$ and, writing $N_q=\#\{b\in I:q\mid b\}$, we have $m_q/N_q=x+o(1)$ uniformly because $m_q=xM/q+O(M^{0.31})$ and $M/q\ge M^{0.51}$. Mertens' theorem gives $x,y\le0.04$ for large $M$.

**First sample.** Define $s=1-\sqrt{1-2\rho}$, so $s-s^2/2=\rho$ and $\rho\le s\le2\rho$. Set $u=s/x\in[y,2y]$. For each pair $(b,p)$ with $b\in I$, $p\in P$ and $p\mid b$, independently mark $b$ with probability $u$. Let $B_0$ be the set of positions receiving at least one mark. For $d\ge1$ write $C_d=\#\{b\in B_0:d\mid b\}$.

Consider a prime power $d=r^j$ with $r\notin P\cup Q$ and $s_d:=\#\{a\in A:d\mid a\}>0$. Since $dpq\le M$ for some pair, $H=M/d\ge M^{0.78}$. Summing $H/(pq)$ over the possible pairs gives $s_d\le \rho H$. Two-term Bonferroni on target multiples of $d$ gives
$$
 \mathbb E C_d\ge H(ux-u^2x^2/2)-O(|P|^2+|P|)
 =\rho H-O(M^{0.62}).
$$
Here we use $\#\{b\in I:dt\mid b\}=M/(dt)+O(1)$ for individual primes $t=p$ and pairs $t=pp'$. The number of possible $d$ is at most $M^{0.22}$, so the total error in the means is $O(M^{0.84})$. Distinct positions are selected independently, hence $\mathrm{Var}(C_d)\le H+1$. The sum of the expected absolute deviations is at most $\sum_{d\le M^{0.22}}\sqrt{M/d+1}=O(M^{0.61})$, giving $\mathbb E\sum_d(s_d-C_d)_+=o(M)$.

We can also repair all demands for $p\in P$ at total cost $o(M)$. The number of positions with their own $p$-mark has mean $u(M/p+O(1))\ge m_p-O(1)$ and standard deviation $O(\sqrt{M/p+1})$. Sum over $p\le M^{0.31}$. There are no positive demands for $p^2$ or $q^2$.

**Size of the union.** The three-term *upper* Bonferroni inequality for the same marks without the condition $d\mid b$ gives
$$
 M^{-1}\mathbb E|B_0|\le s-s^2/2+s^3/6+o(1)=\rho+s^3/6+o(1).
$$
In the quadratic term diagonals cost $O(\sum_{p\in P}p^{-2})=o(1)$. In the positive cubic term we may extend the sum to $x^3/6$. The counting errors for one, two and three primes total $O(M^{0.93})=o(M)$.

**Credit for $Q$.** On interval $I$ put $N(b)=\#\{p\in P:p\mid b\}$ and $L(b)=\#\{q\in Q:q\mid b\}$. Angle brackets denote the average over $b\in I$. Counting multiples of admissible products gives
$$
 \langle NL\rangle=xy+o(1),\quad
 \left\langle\binom N3\right\rangle\le x^3/6+o(1),\quad
 \langle L^2\rangle\le y+y^2+o(1).
$$
The respective errors are $O(M^{-0.20}),O(M^{-0.07}),O(M^{-0.02})$. Put $K=\lceil20(1+x/y)\rceil$. For $k>K\ge20$ we have $k^2\le (7/K)\binom k3$. Thus
$$
 \langle NL1_{N>K}\rangle\le\sqrt{\langle N^2 1_{N>K}\rangle\langle L^2\rangle}
 \le xy\sqrt{\frac{7(1+y)x}{6Ky}}+o_{\rho_0}(1)
 \le xy/2+o_{\rho_0}(1).
$$
For any $k\ge0$, Bernoulli's inequality gives $1-(1-u)^k\ge uk/(1+uk)$. For $N(b)\le K$ the probability of selecting $b$ is thus at least $uN(b)/(1+uK)$. Since $C_q\le N_q$ we have $\min(m_q,C_q)\ge(m_q/N_q)C_q$, whence
$$
 M^{-1}\mathbb E\sum_{q\in Q}\min(m_q,C_q)
 \ge (x+o(1))\langle L(1-(1-u)^N)\rangle
 \ge\frac{xu\rho}{2(1+uK)}-o_{\rho_0}(1).
$$
Here $xu=s\ge\rho$ and $uK\le42y+40x\le3.28$. The resulting lower bound is at least $\rho^2/8.56-o_{\rho_0}(1)$.

Each missing unit of demand on $q$ can be repaired by adding one position. The total number of such repairs is at most $n-\sum_q\min(m_q,C_q)$. Likewise add previously unselected multiples for positive deficits on the other levels. The full interval contains at least as many multiples of each level as $A$, so the positions exist. Taking the union of the additions only reduces the cost. Substitution of the expected values shows that some choice satisfies
$$
 \tau(A,I)\le 2n+M(s^3/6-\rho^2/8.56)+o_{\rho_0}(M)
 \le 2n-\rho^2M/10+o_{\rho_0}(M).
$$
The final inequality follows from $s^3/6\le(4/3)\rho^3$, $\rho\le0.04^2$ and $1/8.56-(4/3)0.04^2>0.1$. For an interval containing zero choose zero. Reflect negative intervals.
