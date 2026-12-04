# Erdős problem 708: exclusion of large weighted reciprocal mass

Let $J=[1,M]\cap\mathbb Z$, let $I$ be an interval of $M$ positive integers, and let $A\subset J\setminus\{1\}$ and $n=|A|$. For primes $p\le M$ fix prices $w_p\in[0,1]$ and write
$$
 X(v)=\sum_{p\le M}w_pv_p(v),\qquad
 \Phi_A(w)=\sum_{a\in A}X(a)-\sum_{b\in I}(X(b)-1)_+,
 \qquad m=\sum_{p\le M}\frac{w_p}{p}.
$$
Here $v_p(v)$ is the exponent of $p$ in $v$ and $(x)_+=\max(x,0)$.

**Theorem.** If $m\ge1263/1000$ then, uniformly in prices, $A$ and the shift,
$$
 \Phi_A(w)\le 2n-\frac{M}{4000}+o(M).
 \tag{1}
$$
Consequently, when $n\ge cM$ for fixed $c>0$, a counterexample to $(2+o(1))n$ must have optimal dual prices satisfying $m<1263/1000$ for sufficiently large $M$. The previous two-moment exclusion used $3-\sqrt3=1.267949\ldots$ with zero margin at equality.

## 1. Rows with exactly two retained primes

Set $D(s)=\rho(e^s)$, where $\rho$ is the Dickman function. We use [Theorem 1.2 of Terence Tao's *Sieving by coprime numbers*](https://terrytao.wordpress.com/wp-content/uploads/2026/02/erdos783-2.pdf), attributed there to Hildebrand. If $\mathcal P$ is a set of primes with $\sum_{r\in\mathcal P}1/r\le L$ and $H$ is a positive integer, the fraction of integers in $[1,H]$ divisible by none of them is at least
$$
 D\left(\sum_{r\in\mathcal P}1/r\right)-o_L(1)
$$
as $H\to\infty$, uniformly in $\mathcal P$. The function $D$ decreases to zero and is convex. Indeed, for $s>0$ the Dickman equation gives $D'(s)=-\rho(e^s-1)$, whose right-hand side is nondecreasing.

Fix arbitrary prices $u_p\in[0,1]$ of bounded mass $t=\sum u_p/p$. Independently retain each $p$ with probability $u_p$, once for all the primes. For a uniform $v\in J$ let $K$ count the distinct retained prime divisors of $v$. Write
$$
 A_2=\mathbb E\binom K2=\sum_{p<q}\frac{u_pu_q}{M}\left\lfloor\frac{M}{pq}\right\rfloor .
$$
We claim that
$$
 \Pr(K=2)\ge D(t) A_2-o(1).
 \tag{2}
$$
For $p<q$ with $pq\le M/\log M$, consider the event that $v$ is divisible by $pq$, that $p,q$ are retained, and that no other retained prime divides $v$. Given $pq\mid v$, the quotient $v/(pq)$ is uniform in $[1,H]\cap\mathbb Z$ with $H=\lfloor M/(pq)\rfloor$. For $r\ne p,q$, $r\mid v$ holds exactly when $r\mid v/(pq)$.

Let $S$ denote the random reciprocal mass of the retained primes $r\le H$, $r\ne p,q$. Independence gives $\mathbb E S\le t$ and permits the use of Hildebrand's estimate independently of the labels $p,q$. For fixed $L>0$ the expected fraction of quotients avoiding these primes is at least
$$
 \mathbb E\bigl[D(S)\mathbf 1_{S\le L}\bigr]-o_L(1)
 \ge D(t)-D(L)-o_L(1).
$$
The last bound uses Jensen's inequality and monotonicity of $D$. Here $H\ge\lfloor\log M\rfloor$, so the error tends to zero uniformly in all pairs considered. Sending $L\to\infty$ gives the uniform lower proportion $D(t)-o(1)$.

The events for distinct pairs are disjoint. Discarded pairs $M/\log M<pq\le M$ contribute $o(1)$ to $A_2$. For fixed smaller $p$ the possible $q$ lie between $\max\{\sqrt{M/\log M},M/(p\log M)\}$ and $M/p$. In a nonempty window the lower endpoint is at least $M^{0.4}$ for large $M$ and the endpoint ratio is at most $\log M$. Mertens' theorem gives uniform reciprocal mass $o(1)$ for each window. Summing in $p$ with weight $u_p/p$ costs $o(1)$ since $t$ is bounded. This proves (2).

## 2. Capping the dual objective

For every integer $k\ge0$,
$$
 \min(k,2)\ge k-\frac13\binom{k}{2}+\frac13\mathbf 1_{k=2}.
 \tag{3}
$$
For $k\le4$ inspect the five values. At $k\ge5$ the difference without the indicator is $(k-3)(k-4)/6\ge0$. Obtain $u_p$ by lowering the original weights $w_p$ to total mass $t=1263/1000$, possible under $m\ge t$. At each $v$ the conditional mean of $K$ is at most $X(v)$. Concavity gives $\min(X(v),2)\ge\mathbb E[\min(K,2)\mid v]$. Moreover,
$$
 \mathbb E K=t+O(\pi(M)/M),\qquad A_2\le t^2/2.
$$
Sum (3), apply (2) and use $D(t)\le1$ to obtain
$$
 \frac1M\sum_{v\in J}\min(X(v),2)
 \ge t-\frac{1-D(t)}{6}t^2-o(1).
 \tag{4}
$$

For every prime power $p^j$ there are at least as many multiples in $I$ as in $J$. Hence $\sum_{b\in I} X(b)\ge\sum_{v\in J}X(v)$ and, since $\min(X,1)\le1$,
$$
 \sum_{b\in I}(X(b)-1)_+ - \sum_{v\in J}(X(v)-2)_+
 \ge \sum_{v\in J}\min(X(v),2)-M.
$$
Every row $a\in A$ satisfies $X(a)\le2+(X(a)-2)_+$. Equation (4) therefore gives
$$
 \Phi_A(w)\le 2n-M\left(t-\frac{1-D(t)}{6}t^2-1\right)+o(M).
 \tag{5}
$$
Formula (5) holds for any fixed threshold $t\le m$.

## 3. Rational check of the threshold

For $x>1$ we have $x\rho(x)=\int_{x-1}^x\rho(v)\,dv$ by the differential equation and equality at $x=1$. For $x=k/20$ the lower Riemann sum at the right endpoints followed by moving the final term gives
$$
 (k-1)\rho(k/20)\ge \sum_{j=k-19}^{k-1}\rho(j/20).
$$
Set $L_j=10^9$ for $0\le j\le20$ and subsequently define
$$
 L_k=\left\lfloor\frac{\sum_{j=k-19}^{k-1} L_j}{k-1}\right\rfloor.
$$
Induction gives $\rho(k/20)\ge L_k/10^9$. We obtain $L_{71}=12403154$, hence $\rho(71/20)\ge3/250$. The exponential series and a geometric bound on the tail after the twelfth term give
$$
 e^t\le \sum_{j=0}^{12}\frac{t^j}{j!}
       + \frac{t^{13}/13!}{1-t/14}<71/20.
$$
Consequently $D(t)\ge3/250$, and
$$
 t-\frac{1-3/250}{6}t^2>1+\frac1{4000}.
$$
The Lean kernel checks the three finite computations and (3) in `MassThreshold.lean`. The written proof supplies the sieve estimate, Mertens' theorem and the asymptotic arguments.

For the counterexample corollary let $z_b\in[0,1]$ denote fractional selection of a target position. Feasibility requires $\sum_b z_b v_p(b)\ge\sum_{a\in A}v_p(a)$ for all $p\le M$. The all-ones vector is feasible by counting multiples. The dual maximum equals $\max\Phi_A(w)$ over $w_p\ge0$. When $w_p>1$, clipping this price to one cannot decrease the objective: on target multiples of $p$ the hinge is linear throughout the segment, and the available total $p$-adic valuation dominates demand. At most $\pi(M)$ variables are strictly fractional in an optimal vertex. Rounding them upward adds at most $\pi(M)=o(n)$ when $n\ge cM$.
