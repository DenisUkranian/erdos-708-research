# Problem 708. The one-third threshold and independent rounding of optimal heavy prices

Let $J=[1,M]\cap\mathbb Z$, $A\subseteq J$ and let $I$ be a positive interval of length $M$. For a fixed nonnegative background load $C(v)$ consider
\[
 \Phi_C(w)=\sum_{a\in A}(C(a)+X_w(a))
      -\sum_{b\in I}(C(b)+X_w(b)-1)_+,
 \qquad X_w(v)=\sum_pw_pv_p(v).
\]
Maximize over the adjustable coordinates $w_p\in[0,1]$ with the background fixed. In the original problem the background is zero or contains a fixed part of the small-prime prices. Unless otherwise specified, all maximizers below are exact.

## Independent endpoint choice for each heavy prime

Split $w$ into heavy prices $H=\{p:w_p>1/2\}$ and light prices. Leave the unit prices fixed. For each $h$ with $1/2<w_h<1$ consider only target rows where $h$ is the unique heavy occurrence, counted with multiplicity. On these rows put $L_b=C(b)+\sum_{p\notin H}w_pv_p(b)$ and $\delta_h=1-w_h$. Let $N_h^=$ denote the number of rows with $L_b=\delta_h$.

For each $h$ there is a parameter $\theta_h\in[0,N_h^=]$ and two exact costs
\[
\begin{aligned}
 D_h^\uparrow&=\sum_{L_b<\delta_h}L_b+\delta_h(N_h^=-\theta_h),\\
 D_h^\downarrow&=\sum_{\delta_h<L_b<1/2}(1/2-L_b)
                    +(1/2-\delta_h)\theta_h.
\end{aligned}
\tag{1}
\]
If $v$ varies only over the fractional heavy coordinates, replacing each with $1/2$ or $1$, then
\[
 \Phi_C(w)-\max_v\Phi_C(v)
 =\sum_{h:\,1/2<w_h<1}\min(D_h^\uparrow,D_h^\downarrow).
 \tag{2}
\]
Thus each heavy prime may be rounded separately. Target terms with at least two heavy occurrences are affine on the whole box $[1/2,1]$ of new heavy prices. The only nonlinear terms each involve an individual $h$. The remaining target part and the canonical linear sum are affine, leaving the following expression for the contribution of $h$:
\[
 F_h(u)=D_h u-\sum_b(u+L_b-1)_+
\]
for some coefficient $D_h$. Optimality at $u=w_h$ gives $D_h=\#\{b:L_b>\delta_h\}+\theta_h$. Subtracting $F_h(1)$ and $F_h(1/2)$ gives (1). Independence of the maxima gives (2). The pointwise subgradient differences are verified in `OptimalPath.lean`.

On a row with $0<L_b<1/2$ the cost of averaging the endpoints is
\[
 \min\big((2w_h-1)L_b,,2\delta_h(1/2-L_b)\big).
 \tag{3}
\]
which also bounds the right side of (2) after summation. Take the convex combination of costs with coefficients $2w_h-1$ and $2\delta_h$; the unknown $\theta_h$ cancels. Formula (3) holds for any price vector $w$ as the cost of mean-preserving independent rounding. For $w_h=2/3$ and $L_b=1/3$ its value is $1/9$.

The [comparison for light and unit prices](FullMixedCore_RU.md) applies to the rounded vector if $C$ consists of an arbitrary small core and a constant in $[0,1]$, with the adjustable prices on exterior primes. Consequently (2) gives $\Phi_C(w)\le2|A|+o(M)$ when the total cost is $o(M)$. Accounting for both sides of the threshold for $h$ can give zero cost even when mixed rows have positive total mass.

## The one-third threshold for a constant background

Let $C(v)=c_0\in[0,1)$ and $d=1-c_0$. Hold coordinates $w_p=0$ and $w_p\ge d$ fixed. Replace all others by $d/2$, obtaining the baseline vector $v$. On a target row with no positive fixed label put $k=\sum_{0<w_p<d}v_p(b)$ and $W=X_w(b)$. For any optimal $w$,
\[
 0\le\Phi_{c_0}(w)-\Phi_{c_0}(v)
 \le\sum_{\substack{b\text{ with no fixed positive label}\\k\ge3,\ W\le d}}
          d(k/2-1).
 \tag{4}
\]
The lower bound in (4) is optimality. For the upper bound consider $v+t(w-v)$ on $[0,1+\varepsilon]$. The path is feasible because at $t=1$ no adjustable coordinate is on the boundary of $[0,1]$. With a positive fixed label the target hinge stays affine and the cost is zero. Without such a label the initial and final hinge arguments are $d(k/2-1)$ and $W-d$. For $k=0,1$ both are negative, and for $k=2$ the initial argument is zero. For $k\ge3$ the cost is the initial positive argument only when the final argument is nonpositive. This is the right-slope formula of the [optimal-path lemma](OptimalPath_RU.md).

If all positive adjustable prices are at least $d/3$ then (4) retains only rows without a positive fixed label having exactly three occurrences of price $d/3$. Hence
\[
 \Phi_{c_0}(w)-\Phi_{c_0}(v)
 \le\frac d2\,\#\{b\in I:k=3,\ \text{all three prices equal }d/3,
                    \text{ no fixed positive label}\}.
 \tag{5}
\]
If all positive prices strictly exceed $d/3$ the objectives are equal. Normalizing by $u_p=\min(v_p/d,1)$ gives baseline prices $0,1/2,1$. Counting multiples of prime powers transfers the linear excess $(v_p-d)_+$, while the normalized source hinge at $1+1/d$ is at most the hinge at two. Consequently in the strict case $\Phi_{c_0}(w)\le 2|A|+o(M)$ by the [mixed-price comparison with a small core](FullMixedCore_RU.md). For $c_0=0$ this excludes every exact global optimum with positive prices strictly above $1/3$, including arbitrary mixtures on both sides of $1/2$, as a witness against the bound.

For $c_0=0$, if all primes of price $1/3$ are at most $M^{1/3}$ and the smallest such prime tends to infinity, (5) costs at most $M\kappa^3/12+o(M)$, where $\kappa=\sum_{p:w_p=1/3}1/p$. Repetitions involve $o(M)$ target rows and the third factorial divisor moment bounds the number of these triples. All triple products are admissible and the total counting error is at most $O(\pi(M^{1/3})^3)=o(M)$.

With a variable background the prices on separate profiles cannot be optimized independently. The transition formula nevertheless gives an exact rowwise account for the baseline price $v_p=1/2$ on all adjustable positive coordinates. For $w_p\ge1/3$ with the fixed unit labels unchanged, rows without these labels and with one adjustable occurrence can cost $|C(b)-1/2|$ on crossing the target threshold. Two occurrences can cost $C(b)$ for $C(b)+W\le1$. Three cost $1/2$ only for $C(b)=0$ when all three prices equal $1/3$. Four or more cost zero.

## Concentrated background and nearly optimal prices

**Theorem.** Let $C(v)=\sum_{p\in S}w_pv_p(v)$ be a fixed part of the prices on an arbitrary set of primes $S$. Put $\mu=\sum_{p\in S}w_p/p$, $V=\sum_{p\in S}w_p^2/p$ and $d=(1-\mu)_+$. Suppose $V=o(1)$ and every positive price outside $S$ is at least $(1/3+\eta)d$ for a fixed $\eta>0$. If $w$ maximizes $\Phi_C$ over coordinates outside $S$ to within $o(M)$, then $\Phi_C(w)\le2|A|+o(M)$. The set $S$ may contain primes of any size. In particular, a nonzero limiting mass of concentrated prices permits exact prices $1/3$ outside $S$.

By the proof for [vanishing quadratic mass](OptimalPath_RU.md#vanishing-quadratic-mass-of-light-prices), the load from primes $p>\sqrt M$ in $S$ and from finite repeated powers has mean $o(1)$ on both windows. Exclude at most one position per prime at the first power $p^e>M$. For the remaining indicators the variance about the reciprocal sum is at most $V+o(1)$ by counting all pairs $p,q\le\sqrt M$. Hence
\[
 \mathbb E_K|\min(C,1)-\min(\mu,1)|=o(1),\qquad K=I,J.
 \tag{6}
\]
This holds even for unbounded $\mu$ since the small indicators have total second-moment error $O((\pi(\sqrt M)^2+\mu\pi(\sqrt M))/M)=o(1)$ by $\mu=O(\log\log M)$.

If $d=o(1)$, (6) already gives a canonical cap of mean $1-o(1)$, which suffices. Otherwise pass to a subsequence with $d\ge d_0>0$. Fix the zeros and all prices $w_p\ge d-d_0/10$ outside $S$. Replace the remaining positive prices by $d/2$ in the baseline vector $v$. The path $v+t(w-v)$ can be extended to $t=1+\varepsilon$, where $\varepsilon>0$ depends only on $\eta,d_0$ and is sufficiently small, for instance $\varepsilon<\min(d_0/40,\eta d_0/4)$. All adjustable coordinates remain in $[0,1]$.

For constant background $\mu$ the target hinge is affine on this path. Without a positive fixed label a single adjustable occurrence stays strictly below threshold $d$ with a margin. With two the baseline sum equals $d$, so the hinge is $t(W-d)_+$. With three or more each adjustable price stays above $d/3$ and the row is saturated. A fixed positive label together with an adjustable one also saturates the row because their sum exceeds $d$. Without adjustable labels the load is independent of $t$. Thus after replacing the background in the target penalty by $\mu$ the objective is affine in $t$.

For any two points on the path the difference of their original target penalties differs from the constant-background difference by at most $2M\mathbb E_I|\min(C,1)-\min(\mu,1)|=o(M)$. The common term $(C-1)_+$ cancels between the hinges, and 1-Lipschitz continuity applies to the truncated background. Comparing slopes requires no change on the source. Near-optimality at $t=1$ and feasibility of $t=1+\varepsilon$ bound the slope of the affine approximate objective by $o(M)/\varepsilon$. Hence
\[
 \Phi_C(w)\le\Phi_C(v)+o(M).
\]

For $v$ the positive normalized prices $\min(v_p/d,1)$ are at least $1/2$. Extract the common summand $(C-1)_+=C-\min(C,1)$ on both intervals, using an upper bound on the source and an exact decomposition on the target. Its target mean dominates its source mean up to $o(1)$ by (6) and counting multiples. Use (6) to replace the remaining capped background by $\mu$, normalize and apply the [half- and unit-price comparison](FullMixedCore_RU.md). For normalized prices in $[1/2,1]$ independently round to one half and one, preserving means. The target hinge is unchanged in expectation since with at least two occurrences it is affine and otherwise zero. Apply convexity on the source to obtain $\Phi_C(v)\le2|A|+o(M)$. For an arbitrary background without concentration, (6) need not hold.

## An arithmetic example forcing ties at one third

Let $p_1,p_2,p_3,p_4=11,13,17,19$, $M=13\cdot17\cdot19=4199$, $I=J$ and
\[
 A=\{11,11\cdot13,17,19,4199\}.
\]
The demand at each of the four primes is two. For every three-element $T\subseteq\{1,2,3,4\}$ we have $\prod_{i\in T}p_i\in I$. Write $x_T=\sum_{i\in T}w_{p_i}$. The linear objective term is $\sum_T(2/3)x_T$ and the target penalty is at least $\sum_T(x_T-1)_+$. Thus
\[
 \Phi(w)\le\sum_T\big((2/3)x_T-(x_T-1)_+\big)\le8/3 .
\]
Each summand has its unique maximum at $x_T=1$. The four equalities imply $w_{p_i}=1/3$ for every $i$. With all other prices zero this vector attains $8/3$ because $11^4>M$ and no row of $I$ can contain four occurrences of the chosen primes. Every optimal vector therefore has these four fractional prices and exact three-occurrence ties. The example itself satisfies coefficient two.

The forced ties persist under small real perturbations of demand. For demands $D_i$ near two give the triple omitting $i$ the coefficient $\theta_i=(\sum_jD_j)/3-D_i$. It remains strictly between zero and one, and the four triples reproduce the linear term with the desired coefficients. Each expression $\theta_i x-(x-1)_+$ still has its unique maximum at $x=1$. Thus perturbing the linear objective cannot in general remove all triple ties, even in an exact arithmetic instance.
