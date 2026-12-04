# Compression of prime-pair graphs with arbitrary edges and a fixed small-prime profile

Let $P\subseteq[M^{0.30},M^{0.31}]$ and $Q\subseteq[M^{0.48},M^{0.49}]$ be sets of primes and fix an integer $D\ge1$. Let $A$ be any set of distinct integers $a\le M$, each divisible by $pq$ for some $p\in P,q\in Q$. The primes $p,q$ are then unique and occur to the first power. In each class $c\pmod D$ write $A_c=A\cap(c\bmod D)$, $n_c=|A_c|$, $H=M/D$ and $\rho_c=n_c/H$. For each prime power $d=r^j$ with $r\notin P\cup Q$ set $m_{d,c}=|\{a\in A_c:d\mid a\}|$ and $d^*=d/\gcd(d,D)$.

**Theorem.** For every interval $I$ of $M$ consecutive integers,
$$
\tau(A,I)\le 2|A|-\frac15\sum_{c\bmod D}\rho_c^2 H+
\sum_{c\bmod D}\sum_{\substack{d=r^j,\ r\notin P\cup Q\\ m_{d,c}>0}}
\left(m_{d,c}-\frac{H}{d^*}(\rho_c+\rho_c^2/100)\right)_+
+o_D(M).
\tag{1}
$$
The construction covers the required number of multiples of each prime power separately, which implies the comparison of total valuations.

**Corollary.** Choose an arbitrary edge set $E_c\subseteq P\times Q$ for each class. If $A_c$ consists of **all** integers in class $c$ up to $M$ divisible by a pair product from $E_c$, then
$$
 \tau(A,I)\le 2|A|-\frac{|A|^2}{5M}+o_D(M).
 \tag{2}
$$
Thus the graph may be incomplete and the edge sets may depend arbitrarily on the fixed small-prime profile. At positive density the saving is linear. For general subfamilies the last term in (1) measures the cost of cofactor concentration.

## 1. Notation and selection of positions

It suffices to take positive $I$ since an interval containing zero admits a one-element cover, and one can reflect negative intervals. Work in a single class $c$ and suppress its index $c$. Write $m_r=|\{a\in A_c:r\mid a\}|$, $x=\sum_{p\in P}1/p$, $y=\sum_{q\in Q}1/q$ and $\rho=n_c/H$. For large $M$ every prime in $P\cup Q$ is coprime to the fixed $D$. By Mertens' theorem $x,y<1/25$ with a fixed margin. Counting multiples of $pq$ in this class gives
$$
 \rho\le xy+o_D(1),\qquad \sum_{p\in P}m_p=\sum_{q\in Q}m_q=n_c.
$$
The error here is $O_D(M^{-0.20})$. If $n_c=0$, no positions are required in this class. Henceforth suppose $n_c>0$. Put
$$
\alpha_p=pm_p/H,\qquad \beta_q=qm_q/H,qquad
t=\rho+\rho^2/100,\qquad s=1-\sqrt{1-2t}.
$$
Uniformly $\alpha_p\le y+o_D(1)$ and $\beta_q\le x+o_D(1)$, since the error in counting each $pq$ is $O(1)$. Thus for a fixed $p$ or $q$ the total error is at most $O(|Q|)$ or $O(|P|)$ before dividing by $H/p$ or $H/q$. In particular, for large $M$ we may take $\rho\le1/625$ and $\alpha_p,\beta_q\le1/25$. We have $s-s^2/2=t$ and
$$
 \rho\le s\le 2t\le(201/100)\rho.
$$

In the target class $I_c=I\cap(c\bmod D)$ mark independently each pair $(b,p)$, $p\mid b$ with probability $u_p=(s/\rho)\alpha_p$. Hence $u_p<1/10$ and $\sum_p u_p/p=s$. Write $B_0$ for the union of marked positions and $C_d$ for the number of selected multiples of $d$ in $I_c$.

For $d=r^j\notin\{p^k:p\in P\cup Q\}$ with positive demand, $\gcd(d,D)\mid c$ is necessary. If $v$ is a product of distinct primes from $P\cup Q$ different from $r$, the Chinese remainder theorem gives
$$
 \#\{b\in I_c:dv\mid b\}=H/(d^*v)+O(1).
$$
Every residual level $d$ under consideration is at most $M^{0.22}$ since $dpq\mid a$ for some source integer $a$. The two-term Bonferroni bound gives
$$
 \mathbb E C_d\ge (s-s^2/2)H/d^*-O(|P|^2+|P|)
 =tH/d^*-O(M^{0.62}).
$$
Different $b$ are selected independently, so the standard deviation of $C_d$ is at most $\sqrt{H/d^*+1}$. The sum of errors from counting multiples is $O(M^{0.84})=o(M)$ and the sum of standard deviations over $d\le M^{0.22}$ is $O_D(M^{0.61}+M^{0.22})$. Thus the expected sum of positive deficits at residual levels is at most
$$
 \sum_{d:m_d>0}(m_d-tH/d^*)_+ +o_D(M).
$$
The demand for $p\in P$ is covered by its own $p$-marks with mean error $O(1)$ and standard deviation $O(\sqrt{H/p+1})$. Summed over $p$ this costs $o_D(M)$ units. There are no squares of primes from $P\cup Q$ on the source.

Three terms of Bonferroni for $d=1$ give the cost upper bound
$$
 \frac{\mathbb E|B_0|}{H}\le s-s^2/2+s^3/6+o_D(1)=t+s^3/6+o_D(1).
$$
Here the diagonal errors in the quadratic term are at most $O(\sum_{p\in P}p^{-2})=o(1)$ and the total floor error is $O(M^{0.93})=o(M)$. Bound the sum over three distinct labels in the positive cubic term by $s^3/6$.

## 2. Covering part of the demand from the second set

On $I_c$ define the intensities
$$
 U(b)=\sum_{p\mid b,\,p\in P}u_p,\qquad
 V(b)=\sum_{q\mid b,\,q\in Q}\beta_q.
$$
Angle brackets mean the sum over $I_c$ divided by $H$, which differs from the uniform mean by relative error $O_D(M^{-1})$. The total rounding errors give
$$
 \langle UV\rangle=s\rho+o_D(1),\qquad
 \langle V^2\rangle\le \rho^2+\rho/25+o_D(1),\qquad
 \left\langle\sum_{p<p'<p'',\,pp'p''\mid b}u_pu_{p'}u_{p''}\right\rangle\le s^3/6+o_D(1).
$$
Indeed, the total errors in counting mixed pairs, pairs from $Q$ and triples from $P$ are respectively $O(M^{0.80}),O(M^{0.98}),O(M^{0.93})$. A repeated label in $V^2$ costs at most $(\max_q\beta_q)\rho\le\rho/25$.

At a position with $U>1$, the exact cubic expansion gives
$$
6\sum_{p<p'<p'',\,pp'p''\mid b}u_pu_{p'}u_{p''}
 =U^3-3U\sum_{p\mid b}u_p^2+2\sum_{p\mid b}u_p^3
 \ge U^3-(3/10)U^2\ge U^2/2.
$$
By Cauchy–Schwarz,
$$
 \langle UV1_{U>1}\rangle
 \le\sqrt{2s^3(\rho^2+\rho/25)}+o_D(1)
 \le s\rho/2+o_D(1).
$$
The last numerical bound follows from
$2s(\rho+1/25)/\rho\le4(1+1/62500)(1/625+1/25)<1/4$.

Each position is selected with probability $1-\prod_{p\mid b}(1-u_p)\ge U/(1+U)$ since $1-u\le(1+u)^{-1}$ and $\prod(1+u_p)\ge1+U$. For $U\le1$ this is at least $U/2$. Let $N_q$ count all multiples of $q$ in the target class. Uniformly $m_q/N_q=\beta_q+O_D(q/M)$ because $N_q=H/q+O(1)$ and $q\le M^{0.49}$. In particular $m_q\le N_q$ for large $M$. Thus $\min(m_q,C_q)\ge(m_q/N_q)C_q$. The coefficient replacement costs $O_D(|Q|)=o_D(M)$ in total since $C_q\le N_q=O(H/q)$, giving
$$
 \frac{1}{H}\mathbb E\sum_q\min(m_q,C_q)
 \ge \frac12\langle UV1_{U\le1}\rangle-o_D(1)
 \ge s\rho/4-o_D(1)\ge \rho^2/4-o_D(1).
$$

## 3. Repair of levels and saturated edge sets

For each level $d$ the target class contains at least the canonical class count of multiples except for a possible deficit of one. Thus each residual demand can be met within its class except for at most one unit. The additional cost is at most the sum of the residual deficits. Combine the selections across all classes and fill remaining level demands in the full $I$, where every level has at least as many multiples as on the full canonical interval. This last repair costs $o_D(M)$ since the number of levels with positive demand is at most $|P|+|Q|+M^{0.22}$ and the number of classes is fixed.

The expected total cost in the class is at most
$$
 2n_c- (1/4-1/100)\rho_c^2H+(s^3/6)H+
 \sum_{d:m_{d,c}>0}(m_{d,c}-tH/d^*)_++o_D(M).
$$
This uses the cost of $B_0$ from Section 1, a supplement for $q$ of at most $n_c-\sum_q\min(m_q,C_q)$ and the repair of the remaining levels. The bounds $s^3/6\le (201/100)^3\rho_c^3/6$ and $\rho_c\le1/625$ give a saving with coefficient at least $1/5$. Some choice attains (1) by averaging.

If $A_c$ is saturated for the graph $E_c$, put $\rho_{E_c}=\sum_{(p,q)\in E_c}1/(pq)$. Then $|\rho_c-\rho_{E_c}|=O_D(M^{-0.20})$. For each residual level of positive demand,
$$
 m_{d,c}\le \rho_{E_c}H/d^*+
 O\bigl(\#\{(p,q)\in E_c:dpq\le M\}\bigr).
$$
The contribution of the first error $\rho_{E_c}-\rho_c$ to the total positive deficit is at most $O_D(M^{0.80}\log M)=o_D(M)$ by $t\ge\rho_c$ and $d^*\ge d/D$. For the second, fix an edge $pq$. The number of prime powers up to $M/(pq)$ is $O((M/(pq))/\log M)$ since $M/(pq)\ge M^{0.20}$ and $\pi(T)=O(T/\log T)$. The sum over edges is $O(M/\log M)=o(M)$. Thus the entire deficit in (1) is $o_D(M)$. By Cauchy–Schwarz $\sum_c\rho_c^2 H\ge |A|^2/M$, which gives (2).

## 4. Linear deficit for every fixed modulus

Take $P,Q$ to be the full sets of primes in the indicated bands and let $R$ consist of the primes in $[M^{0.08},M^{0.09}]$. Let $A$ consist of all $a\le M$ divisible by $pqr$ for some $p\in P,q\in Q,r\in R$. Write $z=\sum_{r\in R}1/r=\log(9/8)+o(1)<0.12$. The pairs $(p,q)$ are still unique. Two Bonferroni terms over $r$ and counting multiples give
$$
 |A|\ge xy(z-z^2/2)M-o(M).
$$
The total floor errors on triples and quadruples are at most $O(M^{0.89})$ and $O(M^{0.98})$. In particular $|A|\asymp M$ by Mertens' theorem. For each fixed $D$ and large enough $M$ all $r\in R$ are coprime to $D$. In each class $\sum_{r\in R}m_{r,c}\ge n_c$. These levels alone contribute a deficit in (1) of at least
$$
 \sum_c\bigl[n_c-(\rho_c+\rho_c^2/100)H z\bigr]
 \ge 0.87|A|.
$$
Thus a fixed profile need not give a small deficit for arbitrary dense subsets. The example measures the deficit of the construction and leaves the lower bound on $\tau(A,I)$ open.

The symmetric-sum identities, removal of tail diagonals, lower bound for the probability of a union of marks and rational constants are verified in `WeightedGraph.lean`. Continuity extends the polynomial inequalities from rational weights to real weights. The counts of multiples, probabilistic selection and deficit estimate are proved above.
