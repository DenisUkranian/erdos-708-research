# A polynomial for the two-threshold comparison

This note derives the dense argument of [the proof submitted by begcdn](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f). Its divisor recursion and half-sampled hinge are in [HalfDivisorSieve.lean](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfDivisorSieve.lean) and [HalfSampleCertificate.lean](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfSampleCertificate.lean). The formal theorem for arbitrary prime weights is [DenseComparison.hinge_bound](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseComparison.lean).

## 1. Finite additive costs

Let $P$ be a finite pool of labels with costs $0\le x_p\le1$ and prices $0\le w_p\le1$. Fix an order in which greater cost means a greater label, breaking ties once. A mask $B\subseteq P$ is feasible when $x(B)=\sum_{p\in B}x_p\le1$. Write $W(B)=\sum_{p\in B}w_p$ and $h_d(x)=(x-d)_+$.

**Certificate.** For each $d\ge0$ there is a polynomial $G_d$ in the hit indicators $y_p=1_{p\in B}$ such that
$$
 h_{2d}(W(B))\le G_d(B)\quad\text{on feasible masks},\qquad
 G_d(B)\le h_d(W(B))\quad\text{on all masks}.
$$
Only feasible monomials $\prod_{p\in S} y_p$ appear. Their coefficients are in $[-1/2,1]$. For $d\le1$, the left hinge bounds $h_{d+1}(W(B))$ from above. The theorem applies directly to real additive costs, including equal costs, and supplies the finite assertion in the [compatible-moment route](../asymptotic_continuation_2026_12_02/MomentRoute.md).

Costs greater than one can be discarded at the start. Such labels occur on no feasible mask and their omission only decreases the target hinge.

### A divisor recursion for fair sampling

For a pool $V\subseteq P$ in decreasing cost order and a base cost $a\ge0$, construct polynomials $L_a^V,U_a^V$ that sandwich $F_V=\prod_{q\in V}(1-y_q/2)$. Both equal one for an empty pool. Write $V'=V\setminus\{q\}$ for the tail after the greatest label $q$. If $a+x_q\le1$, put
$$
 L_a^V=L_a^{V'}-\tfrac12 y_q U_{a+x_q}^{V'},\qquad
 U_a^V=U_a^{V'}-\tfrac12 y_q L_{a+x_q}^{V'}.
$$
If $a+x_q>1$, put $L_a^V=0$ and $U_a^V=U_a^{V'}$. Induction gives the sandwich on every mask. The two recursions subtract the opposite bounds when taking a label. Otherwise $0\le F_V\le F_{V'}$. A coefficient indexed by $S\subseteq V$ has absolute value at most $2^{-|S|}$. For $a\le1$ it vanishes when $a+x(S)>1$. In either recursion the presence or absence of $q$ in $S$ prescribes a unique branch, and taking it supplies the factor $1/2$ and checks the new budget.

Two additional facts hold at a fixed mask. If $a+x(V\cap B)+\max_{q\in V}x_q\le1$, the sandwich is exact. In either branch after removing $q$, the spare budget is at least the greatest remaining cost. This proves exactness by induction, with an empty pool exact unconditionally. If only $a+x(V\cap B)\le1$, then
$$
 0\le L_a^V(B)\le F_V(B)\le U_a^V(B)\le2F_V(B).
$$
When $q$ is absent, apply the inductive assertion to the tail. If the budget test fails, the new lower bound zero suffices. When $q$ is present, the budget test passes and the skip branch is exact because the cost of $q$ supplies its spare. The take branch has a feasible hit budget. With $F'=F_{V'}(B)$ its upper bound is at most $2F'$ and its lower bound is nonnegative. Therefore the new lower bound is at least $F'-2F'/2=0$ and the upper bound at most $F'=2F_V(B)$.

### Comparing the two hinges

For $a,b\in[0,1]$ define the mixed increment
$$
 C_d(t;a,b)=h_d(t+a+b)-h_d(t+a)-h_d(t+b)+h_d(t).
$$
The increment $m_p(t)=h_d(t+w_p)-h_d(t)$ is nondecreasing and lies in $[0,w_p]$. Hence $0\le C_d(t;w_p,w_r)\le1$.

For $p>r$ let $V_r=\{q\in P:q<r\}$ and $a_T=x_p+x_r+x(T)$. Put
$$
 R_{p,r}(B)=
 \sum_{\substack{T\subseteq V_r\cap B\\a_T\le1}}
 2^{-|T|}C_d(W(T);w_p,w_r)L_{a_T}^{V_r\setminus T}(B).
$$
Replacing $L$ by the exact factor $F_{V_r\setminus T}$ and restoring all terms gives the expectation of $C_d(W(T);w_p,w_r)$ when $T$ is a fair independent subset of $V_r\cap B$. Indeed the weight of an exact subset is $2^{-|T|}\prod_{q\in (V_r\cap B)\setminus T}(1-1/2)$. This expectation bounds $R_{p,r}(B)$ from above on every mask. When $p,r\in B$ and $B$ is feasible, none of the terms is suppressed and all are nonnegative. The bound is exact if the costs of $p,r$ and the hits in $V_r$ leave room for an extra $x_r$.

Now set
$$
 J_p(B)=m_p(0)+\tfrac12\sum_{\substack{r\in B\\r<p}}R_{p,r}(B),
 \qquad G_d(B)=\sum_{p\in B}J_p(B).
$$
If the exact fair expectations replace the $R_{p,r}$, the sum in $J_p$ telescopes to the fair average of $m_p$ over all smaller present labels. Each newly added label changes the average by half the corresponding mixed increment averaged over its predecessors. The average is at most $m_p(W(\{q\in B:q<p\}))$ by monotonicity. The sum of these latter increments over $p\in B$ telescopes to $h_d(W(B))$, which proves the target inequality.

On a feasible mask with at least two hits let $p>r$ be the two greatest hits. All pivot contributions strictly below $p$ are exact because the unused hit $p$ supplies the spare. Let $Y$ be the weight of a fair independent sample of the hits smaller than $r$, and let $\xi$ be an independent fair Bernoulli variable. The exact contributions strictly below $p$ sum to $2\mathbb E h_d(Y+\xi w_r)$. This is the telescoping identity just used, applied to the fair expectation of the hinge itself, whose expected increment on adding a label is half its averaged $m_p$. In $J_p$, the hit $r$ supplies the spare for every mixed term below $r$, so $J_p\ge\mathbb E m_p(Y)$ after dropping the nonnegative term involving the pair $p,r$. It follows that
$$
 \begin{aligned}
 G_d(B)&\ge 2\mathbb E h_d(Y+\xi w_r)+\mathbb E m_p(Y)\\
       &=\mathbb E h_d(Y+w_r)+\mathbb E h_d(Y+w_p)\\
       &\ge W(B)-2d .
 \end{aligned}
$$
All the terms in $G_d$ are nonnegative on feasible masks. Combining this with the bound $W(B)-2d$ gives $G_d(B)\ge h_{2d}(W(B))$. With zero hits both sides vanish. With a single hit $p$, the certificate is $h_d(w_p)\ge h_{2d}(w_p)$.

Finally expand $R_{p,r}$ by inserting $\prod_{q\in T}y_q$ and summing over fixed subsets $T\subseteq V_r$. The coefficient indexed by $S\subseteq V_r$ receives terms only from $T\subseteq S$. Each has absolute value at most $2^{-|T|}2^{-|S\setminus T|}=2^{-|S|}$. Hence the coefficient has absolute value at most one and vanishes if $x_p+x_r+x(S)>1$. In $G_d$, each nonsingleton monomial has a unique pair of pivots, its two greatest labels. Its coefficient therefore lies in $[-1/2,1/2]$. Singletons have coefficient $m_p(0)\in[0,1]$.

## 2. Transfer to shifted intervals

Take $x_p=\log p/\log M$ for a pool of primes at most $M$, with $M\ge2$. A monomial for $S$ becomes the indicator of the multiples of the squarefree modulus $\prod_{p\in S}p$. Every supported modulus is at most $M$. The canonical interval has exactly $\lfloor M/a\rfloor$ multiples of modulus $a$, and the shifted interval has either this or one more. For constant $d$, the resulting hinge comparison loses at most $N(P,M)/2$, where $N(P,M)$ is the number of supported possible moduli, including one.

If $d(v)\in[0,1]$ is periodic with fixed integer period $Q$, the coefficient for modulus $a$ is periodic with period $Q$. The coefficient times its divisibility indicator has period $aQ$. Each incomplete period contains at most $Q$ multiples of $a$, and every coefficient is bounded by one in absolute value. The two intervals therefore differ by at most $2Q$ per modulus.

When $\sum_{p\in P}1/p\le K$ for fixed $K$, one has $N(P,M)=o_K(M)$ uniformly in $P$. Given $\eta>0$, choose a fixed finite prime set $F$ with reciprocal sum greater than $K+\log(1/\eta)$ by divergence of the reciprocal prime series. Every supported modulus is coprime to $D=\prod_{q\in F\setminus P}q$. There are at most $M\varphi(D)/D+D$ such integers up to $M$. The density $\varphi(D)/D$ is less than $\eta$ by $1-t\le e^{-t}$. The error $D$ is bounded by the fixed product of $F$. First let $M\to\infty$ and then let $\eta\to0$.

## 3. Full valuations and arbitrary weights

For a prime pool of bounded reciprocal mass, keep valuations at primes up to a fixed $Y$ truncated at a fixed level $K_0$, and keep first occurrences only for larger primes. The small-prime contribution, including any bounded nonnegative constant background, is a periodic load $u(v)$ with period $\prod_{q\le Y,\ q\ {\rm prime}}q^{K_0}$. Write $W(v)$ for the remaining distinct load. Put $a=(u-1)_+$ and $d=(1-u)_+$. Then
$$
 h_1(u+W)=a+h_d(W),\qquad h_2(u+W)\le a+h_{d+1}(W).
$$
The periodic term $a$ has a bounded interval discrepancy. The source loss from dropping repeated factors at primes above $Y$ is at most $M/Y$ by $\sum_{q>Y}1/[q(q-1)]\le1/Y$. The loss from truncating the valuations at primes up to $Y$ is at most $MY/2^{K_0}$ by counting multiples of the discarded powers. Restoring target valuations only increases the target hinge. Choosing $Y,K_0$ large then taking $M\to\infty$ gives the comparison for the bounded pool.

To remove the reciprocal-mass restriction, set $S=\{p\in P:p\le\sqrt M\}$ and $\nu=\sum_{p\in S}w_p/p$. For any subgroup of $S$ with weights at most $b$, the first-occurrence load has mean square deviation from its reciprocal mean $m$ at most $bm+3b^2$ on either interval. Expand the square and count multiples of each $p$ and each distinct product $pq$. For off-diagonal terms the deviation is at most $3/M$ before weighting, while the diagonal contributes at most $1/p+3/M$. Use $|S|^2\le M$ and $\sum w_p^2/p\le bm$.

If $\nu\ge8$, the canonical proportion where the $S$-load is below two is at most $(\nu+3)/(\nu-2)^2\le1/2$ by Chebyshev. The average canonical cap $\min(2,X_w)$ is therefore at least one. The average target cap $\min(1,X_w)$ is at most one, and the full linear load sum increases under translation by the levelwise multiple counts. Subtract the caps from their linear loads to obtain the hinge comparison.

Otherwise choose $b>0$ small and let the strong pool contain weights at least $b$. Its reciprocal mass among primes through $\sqrt M$ is at most $8/b$. Primes above $\sqrt M$ have disjoint sets of multiples on the canonical interval and $M/p\le2\lfloor M/p\rfloor$, so their reciprocal mass is at most two. The strong pool has bounded reciprocal mass. Replace the first-occurrence sum of weak primes up to $\sqrt M$ by its reciprocal mean. Cauchy–Schwarz gives a total error at most $M\sqrt{8b+3b^2}$ on each interval. The rest of the weak load costs at most $2bM$ on the source. The repeated occurrences below $\sqrt M$ cost at most $bM\sum_p1/[p(p-1)]\le bM$, and each source integer has at most one prime factor exceeding $\sqrt M$. Dropping the remainder on the target can only lower its hinge. Apply the bounded-pool comparison to the strong primes and the constant weak background, using that the hinges are 1-Lipschitz. Take $M\to\infty$ at fixed $b$, then $b\to0$.

This proves, uniformly over prices and positive shifts,
$$
 \sum_{v\le M} (X_w(v)-2)_+
 \le \sum_{v\in I}(X_w(v)-1)_+ +o(M).
$$
The uniform comparison gives the fractional bound $2|A|+o(M)$ for every $A\subseteq[2,M]$. Vertex rounding adds at most $\pi(M)=o(|A|)$ at fixed positive density. The vanishing-density part of the asymptotic uses a separate estimate with error of order $o(|A|)$.

