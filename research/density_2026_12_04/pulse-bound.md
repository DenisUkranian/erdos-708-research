# A uniform additive bound for every dual price vector

Let $J=[1,M]\cap\mathbb Z$, let $I$ be any positive interval of $M$ consecutive integers, and put $X_w(v)=\sum_{p\le M}w_pv_p(v)$ for arbitrary prices $0\le w_p\le1$. For $n=|A|$ and $A\subseteq J$, write $\Phi_A(w)=\sum_A X_w-\sum_I(X_w-1)_+$. Set $c=5-2\sqrt6=0.1010205144\ldots$, the smaller root of $8c=(1-c)^2$.

**Theorem.** Uniformly over all shifts, sources, and prices,
$$
 \sum_{v\in J}(X_w(v)-2)_+\le \sum_{b\in I}(X_w(b)-1)_+ +cM+o(M),
 \qquad \sup_w \Phi_A(w)\le2n+cM+o(M).
$$
The only analytic input beyond elementary counting is the [established uniform comparison for prices in $[0,1/2]\cup\{1\}$](../asymptotic_2026_12_02/dual/FullMixedCore_RU.md). Rounding the original ordinary LP then adds at most $\pi(M)=o(M)$. At density $1/4$ the resulting leading upper coefficient is $2+4c=2.4040820577\ldots$. The added term is proportional to $M$.

**A common random price vector.** Choose $t$ uniformly in $[0,1]$. Keep each unit price fixed. For a fractional heavy price $1/2<w<1$, replace it by $1$ when $t\le\theta=2w-1$ and by $1/2$ otherwise. For each light price $w\le1/2$ set $k(w)=\min(w,1/2-w)$. On $t<c$ replace it by $w-k(w)$, on $t>1-c$ replace it by $w+k(w)$, and at other $t$ keep it unchanged. The same $t$ is used for all primes and repeated factors. Every transformed price is in $[0,1/2]\cup\{1\}$ and has its original expectation. Write $Y(t)$ for the load at a row and $X=\mathbb E Y$. Convexity gives $\mathbb E(Y-2)_+\ge(X-2)_+$. It suffices to bound $G=\mathbb E(Y-1)_+-(X-1)_+$ by $c$ on every target row. We will also use $G=\min(\mathbb E(Y-1)_+,\mathbb E(1-Y)_+)$.

**Row bound.** A unit or at least two fractional-heavy occurrences ensure $Y\ge1$ throughout, so $G=0$. Write $S$ for the sum of all the light prices, with multiplicities, and $K=\sum k(w)$ on that same list. Thus $0\le K\le S$ and the rounded light load takes values $S-K,S,S+K$.

Without a heavy occurrence, $G=c(K-|S-1|)_+\le c$. With exactly one fractional heavy occurrence and $S\ge1/2$, a negative value of $Y-1$ is possible only on the early interval of length $c$ when this heavy has been rounded down. There the deficit is at most $1/2$, giving $G\le c/2$.

It remains to consider $S\le1/2$ and exactly one heavy with parameter $\theta$. Put $u=1/2-S$. If $\theta<c$, the heavy is rounded up only on the early interval, providing at most $\theta S$ in expected positive excess. When rounded down the positive excess is at most $K$ and occurs only on the late interval, providing at most $cK$. Since $S+K\le1$, this gives $G\le c$. If $\theta>1-c$, the heavy is rounded down for less than $c$ of the parameter interval, and has deficit at most $1/2$, so $G\le c/2$.

For $c\le\theta\le1-c$, rounding up contributes $\theta S-cK$ in expected positive excess. Rounding down contributes $c(K-u)_+$. Subtracting the unrounded hinge gives the exact expression
$$
 G=\min(\theta S,(1-\theta)u)-c\min(K,u).
$$
Set $x=\min(S,u)$. One has $K\ge x$. In fact, if every light occurrence is at most $1/4$, then $K=S$. Otherwise there is a single occurrence $w>1/4$, since $S\le1/2$, and $K=1/2+S-2w\ge1/2-S$. The smaller of $\theta S,(1-\theta)u$ is at most $Su/(S+u)=2Su=x(1-2x)$. It follows that
$$
 G\le (1-c)x-2x^2\le(1-c)^2/8=c.
$$
Finally average the previous two-threshold estimate for the rounded vectors. Its error is uniform in the prices, so the integral over $t$ has the same $o(M)$ error. The source inequality $\sum_A X_w\le 2n+\sum_J(X_w-2)_+$ proves the dual estimate.

### Sharpness of the rowwise argument

For a centered rounding to the previously established price class, the constant $c$ is optimal for a uniform bound on the target Jensen loss of an individual row. Consider $N$ distinct light prime labels of price $1/N$ and one heavy of price $1-v$, with $v=k/N$ strictly between 0 and $1/2$. Write $U_j$ for the randomized, mean-preserving price for each label and $B=\sum_{j=1}^N U_j$. The row containing all lights has mean one and Jensen loss $G_0=\mathbb E|B-1|/2$. The row containing the heavy and a $k$-subset $T$ of lights has mean one and loss $G_T=\mathbb E|U_h+\sum_{j\in T}U_j-1|/2$. Jensen averaging over all $T$ and the triangle inequality give
$$
\operatorname{avg}_T G_T+v G_0\ \ge\ \tfrac12\mathbb E|U_h-(1-v)|.
$$
Since $U_h\in[0,1/2]\cup\{1\}$, its mean forces $\Pr(U_h=1)\ge1-2v$, and $\tfrac12\mathbb E|U_h-(1-v)|=v\Pr(U_h=1)$. Hence at least one row has loss $\ge v(1-2v)/(1+v)$. The supremum over rational $v\in(0,1/2)$ is $c$, as follows from $c(1+v)-v(1-2v)=2(v-(1-c)/4)^2$.

There is also an obstruction on an actual interval even when all active primes are macroscopic. Within $(M^{1/12},M^{1/5})$, choose five disjoint bands of primes with reciprocal sums tending to $r_0=1/125$ and $r_1=r_2=r_3=r_4=1/5$. Such bands exist by the prime harmonic sum asymptotic since $\log(12/5)>101/125$. Give the first band's primes price $3/4$, the others' primes price $1/4$, and every remaining prime price zero. Choose one prime per band independently with probabilities proportional to its reciprocal. For each tuple consider the all-four-light row and the four heavy-plus-one-light rows. The preceding argument with $(N,k)=(4,1)$ gives $G_0+\sum_{j=1}^4G_j\ge1/2$ for every tuple.

For each resulting active part $d$ (pure four-light product or mixed two-prime product), $d\le M^{4/5}$. The number of integers in $[1,M]$ whose full active part is $d$ is at least $\lfloor M/d\rfloor(1-R)$ by the union bound on active-prime divisors of the quotient, where $R$ is the sum of all active prime reciprocals and tends to $101/125$. Distinct active parts give disjoint events. Apply the tuple bound with normalized reciprocal weights. Since the minimum of $r_1r_2r_3r_4$ and the four numbers $r_0r_j$ is $1/625$, the normalized total target Jensen loss has lower limit at least
$$
\frac{1}{2}\Big(1-\frac{101}{125}\Big)\frac{1}{625}=\frac{12}{78125}.
$$
This lower bound applies to every centered randomized rounding to $[0,1/2]\cup\{1\}$, with arbitrary dependence between labels. Even the same interval $I=J=[1,M]$ has this obstruction. Its true two-threshold difference is nonpositive on identical intervals, by the pointwise ordering of the hinges. To prove a vanishing total error by rounding one must also exploit the source-side Jensen gain or slack in the endpoint bound.
