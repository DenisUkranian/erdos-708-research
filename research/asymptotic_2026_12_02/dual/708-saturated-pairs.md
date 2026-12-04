# Saturated families of pairs of large primes under arbitrary shifts

**Theorem.** Fix $1/3<\alpha<\beta<1/2$. Let $P$ be any set of primes from $[M^\alpha,M^\beta]$ and let $A$ consist of all integers $a\le M$ divisible by two distinct primes in $P$. In every interval $I$ of $M$ consecutive integers there is a set $B$ covering the multiplicity requirement for every prime-power level, with
$$
 |B|\le 2|A|+o_{\alpha,\beta}(M).
$$
The error is uniform in $P$ and in the shift. If $M=\max A$ and $|A|\ge\rho M$ for fixed $\rho>0$, then $\tau(A,I)\le(2+o(1))|A|$. The set $A$ may have positive density and the target interval can contain linearly many positions with three overlapping pair requirements. For the full range $P$ the density tends to $\tfrac12\log^2(\beta/\alpha)$.

**Proof.** Consider positive intervals. An interval containing zero admits a singleton cover, and negative intervals reduce by reflection. Write
$$
 \lambda=\sum_{p\in P}1/p\le \log(\beta/\alpha)+o(1)<1.
$$
By $3\alpha>1$, every $a\in A$ contains exactly two distinct prime factors from $P$, each to exponent one. For $p\in P$ let $m_p$ count rows of $a$ divisible by $p$ and let $N_p$ count multiples of $p$ in $I$. Then
$$
 m_p=\sum_{q\in P\setminus\{p\}}\lfloor M/(pq)\rfloor,\qquad
 m_p\le \lfloor M/p\rfloor\le N_p,\qquad \sum_p m_p=2|A|.
$$
Let $\xi=\min(\alpha,1-2\beta)>0$. Uniformly in $p\in P$,
$$
 u_p:=m_p/N_p=\lambda+O(M^{-\xi}).
$$
Indeed, omitting $q=p$ costs $1/p$. Integer parts in the numerator cause an error at most $|P|\le M^\beta$, and $N_p=M/p+O(1)$. Summing similarly over all pairs gives $|A|/M=\lambda^2/2+o(1)$.

Independently for different $p$ choose a uniform $m_p$-element subset $B_p$ of the $N_p$ multiples of $p$ in $I$. Their union $B_0=\bigcup_p B_p$ already covers all requirements for primes $p\in P$ and $|B_0|\le2|A|$. We estimate the remaining uncovered levels.

Let $d=r^j$ be a power of a prime $r\notin P$ dividing at least one member of $A$. Put $H=M/d$, so $H\ge M^{2\alpha}$. Write $s_d=\#\{a\in A:d\mid a\}$ for its source demand and put $t=\sum_{p\in P,\ p\le\sqrt H}1/p$. Since $d$ is coprime to each pair under consideration,
$$
 s_d=\sum_{p<q\in P,\ pq\le H}\lfloor H/(pq)\rfloor
 \le H\bigl(t(\lambda-t)+t^2/2\bigr)=H(\lambda t-t^2/2).
 \tag{1}
$$
Every admissible pair has at least one endpoint at most $\sqrt H$.

For each target position $b$ divisible by $d$ apply Bonferroni to the events $b\in B_p$ using only $p\le\sqrt H$ with $p\in P$. For each such pair $p,q$ the events are independent. Summation and counting multiples give the following estimate for $C_d=\#\{b\in B_0:d\mid b\}$:
$$
 \mathbb E C_d\ \ge\ H(\lambda t-\lambda^2 t^2/2)
   -O_{\alpha,\beta}\bigl(HM^{-\xi}+H/(\log M)^2\bigr).
 \tag{2}
$$
For the first term use $N_I(dp)=H/p+O(1)$ and for the second $N_I(dpq)=H/(pq)+O(1)$. The total floor error on singleton and pair intersections is at most $O(\pi(\sqrt H)^2+\pi(\sqrt H))=O(H/(\log M)^2)$ since $H\ge M^{2\alpha}$. In the main terms replace $u_p$ by $\lambda$ using the uniform estimate above, as the reciprocal mass is at most $1$ for large $M$. From $\lambda\le1$, (1) and (2) it follows that
$$
 \mathbb E C_d\ge s_d-O\bigl(HM^{-\xi}+H/(\log M)^2\bigr).
$$
The sum of these errors over all relevant $d$ is $o(M)$ because $\sum_{r^j\le M}r^{-j}=O(\log\log(3M))$.

Membership indicators for $B_0$ at distinct positions $b,b'$ have nonpositive covariance. Indeed, for a given $p$, if both positions are divisible by $p$, their probability of simultaneous omission is $(N_p-m_p)(N_p-m_p-1)/(N_p(N_p-1))$, at most the product of their individual omission probabilities. If at least one is not divisible by $p$ there is equality, as also for an empty sample. Multiply over independent $p$, and use that covariance is unchanged by complementing both indicators. Thus $\mathrm{Var}(C_d)\le H+1$ and $\mathbb E|C_d-\mathbb E C_d|\le\sqrt{H+1}$. Every relevant level satisfies $d\le M^{1-2\alpha}$, so summing even over all integers bounds the total fluctuation by
$$
 \sum_{d\le M^{1-2\alpha}}\sqrt{M/d+1}=O(M^{1-\alpha})=o(M).
$$
It follows that $\mathbb E\sum_{r^j}(s_{r^j}-C_{r^j})_+=o(M)$, and some choice of $B_0$ attains this bound. For each deficient level add the required number of distinct multiples, possible since the complete interval has at least as many multiples of that power as $[1,M]$. The union of all additions costs $o(M)$ and covers every prime-power level. Reusing a position for several demands only decreases the size of the final union.

## All primes above the cube root

**Strengthened theorem.** The upper restriction $p\le M^\beta$ and the fixed separation from the cube root can both be removed. For every $P\subseteq\{p\text{ prime}:M^{1/3}<p\le M\}$ and the complete set $A$ of multiples of pair products of distinct members of $P$, the bound $\tau(A,I)\le2|A|+o(M)$ holds uniformly in $P,I$. Every source row again has exactly two such prime divisors, both with exponent one.

**Proof.** Use the same independent samples $B_p$; their densities may now differ substantially. Define
$$
 \lambda_p=\sum_{q\in P\setminus\{p\}: pq\le M}1/q.
$$
As before $m_p=\sum_{q\ne p}\lfloor M/(pq)\rfloor$. For $M/p<M^{1/3}$ both $\lambda_p$ and $u_p=m_p/N_p$ vanish. Otherwise $M/p\ge M^{1/3}$, and the number of positive floor terms is at most $\pi(M/p)=O((M/p)/\log M)$. Replacing $M/p$ by $N_p=M/p+O(1)$ introduces only $O(M^{-1/3})$ since $m_p\le M/p$. Thus $u_p=\lambda_p+O(1/\log M)$ uniformly, with $0\le u_p\le1$ always.

For a relevant $d=r^j$ with $r\notin P$ put $H=M/d\ge M^{2/3}$, $S=\{p\in P:p\le\sqrt H\}$, $t=\sum_{p\in S}1/p$ and $\mu=\sum_{p\in S}u_p/p\le t$. Mertens' theorem gives $t=O(1)$. Every pair with $pq\le H$ occurs in $\sum_{p\in S}\lambda_p/p$ with coefficient at least one, and every pair of distinct primes $S$ is counted twice in this expression. Therefore
$$
 s_d/H\le\sum_{p\in S}\lambda_p/p-\sum_{p<q\in S}1/(pq)
 \le \mu-t^2/2+O(1/\log M).
$$
Here $\sum_{p\in S}1/p^2=o(1/\log M)$. Target Bonferroni on $S$ gives, as above,
$$
 \mathbb EC_d/H\ge \mu-\mu^2/2-O(1/(\log M)^2)
 \ge \mu-t^2/2-O(1/(\log M)^2).
$$
The aggregate error in the means $O(M\log\log M/\log M)$ is $o(M)$. Every relevant level satisfies $d\le M^{1/3}$ and the total fluctuation error in the preceding proof is now $O(M^{2/3})$. Repair the deficient levels as before.
