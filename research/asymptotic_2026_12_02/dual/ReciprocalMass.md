# Erdős–Surányi problem 708: a necessary condition for exceeding coefficient two

Let $J=[1,M]\cap\mathbb Z$, let $I$ be an interval of $M$ positive integers, and let $A\subseteq J\setminus\{1\}$ and $n=|A|$. For prices $0\le w_p\le1$ define
$$
X_w(b)=\sum_{p\le M}w_pv_p(b),\qquad
\Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+.
$$
Let $K(w,y)$ denote the sum of $\sum_{p>y:\,w_p>0}1/p$ over primes $p\le M$.

**Corollary.** For every fixed $\rho,\varepsilon>0$ there exist $c,\eta>0$ such that, for all sufficiently large $M$ and $n\ge\rho M$,
$$
\Phi_A(w)\ge(2+\varepsilon)n
\quad\Longrightarrow\quad
K(w,M^c)>1+\eta.
$$
Thus every sequence violating $\tau(A,I)>(2+2\varepsilon)n$ at $n\ge\rho M$ meets this restriction for each optimal dual vector normalized by $0\le w_p\le1$.

**Proof.** Otherwise, for each $j$ there would be arbitrarily large instances with $K(w,M^{1/j})\le1+1/j$ and $\Phi_A(w)\ge(2+\varepsilon)n$. Select instances with increasing $M$ to obtain a sequence with $y=M^{1/j}$, $\log y=o(\log M)$ and $K(w,y)\le1+o(1)$. The theorem below with $t_0=0$ gives
$$
\Phi_A(w)-2n\le\sum_{a\in J}(X_w(a)-2)_+-\sum_{b\in I}(X_w(b)-1)_+=o(M)=o(n).
$$
This contradiction proves the necessary condition.

For the integral claim allow fractional selection $u_b\in[0,1]$ at each position and require $\sum_{b\in I}u_bv_p(b)\ge\sum_{a\in A}v_p(a)$ for all $p\le M$. Selecting the full interval is feasible by the counts of multiples of prime powers. Eliminating the multipliers for the upper bounds $u_b\le1$ leaves the dual objective $\Phi_A$. Lowering a price $w_p>1$ to one changes the objective by $(w_p-1)(\sum_Iv_p-\sum_Av_p)\ge0$ since the positive part remains linear on every multiple of $p$. A primal vertex has at most $\pi(M)$ fractional coordinates $u_b$: otherwise their columns are dependent and a nonzero sufficiently small perturbation is feasible in both directions. Rounding upward gives $\tau\le\max_w\Phi_A(w)+\pi(M)$. For $n\ge\rho M$ the final additive term is $o(n)$. If $I$ contains zero a single position suffices, and a negative interval may be reflected.

A uniform estimate for arbitrary positive prices on $p>M^c$ remains open. The [joint duality report, §6](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-stage4-joint-threshold-duality.md) reduces it to a common price-family estimate on arbitrary shifts. The previous coverage of all vanishing densities [uses the separate proofs referenced there](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-slow-density-and-fixed-gap.md).

## Hinge comparison with arbitrary prices at small primes

**Theorem.** Let $y=y(M)$ satisfy $\log y=o(\log M)$. For primes $p\le M$ let the prices be $0\le w_p\le1$, with
$$
 K_M=\sum_{p>y:\ w_p>0}\frac1p\le1+o(1).
$$
Allow arbitrary prices on every prime $p\le y$. Put $X(m)=\sum_{p\le M} w_p v_p(m)$. For every interval $I$ of $M$ consecutive positive integers and $0\le t_0\le1$, as $M\to\infty$,
$$
 \sum_{a=1}^M(t_0+X(a)-2)_+\le
 \sum_{b\in I}(t_0+X(b)-1)_+ + o(M)
$$
uniformly in shifts and prices for given upper bounds on $\log y/\log M$ and $(K_M-1)_+$. The support may have divergent reciprocal mass. We may increase $y$ to $\max(y,\log M)$ and assume $y\to\infty$ below.

### Uniform small-prime profiles on long windows

Fix $k\ge1$ and $0<\delta<1/2$. Let $J$ be any interval of length $H\ge M^\delta$, allowing unit changes from rounding the endpoints. For $n$ uniform in $J$ the joint distribution of truncated valuations $a_p=\min(v_p(n),k)$ for $p\le y$ differs by $o_{k,\delta}(1)$ in total variation from independent truncated geometric variables with tails $\Pr(a_p\ge j)=1/p^j$ for $1\le j\le k$, uniformly in the position of $J$.

Indeed write $h=\prod_{p\le y}p^{a_p}$. In both models the expectation of $\log h$ is at most
$$
 k\sum_{p\le y}(\log p)(1/p+O(1/H))\ll k(\log y+y/H)=o(\log H).
$$
Hence the probability of $h>H^{1/2}$ is $o(1)$ uniformly. A fixed $h\le H^{1/2}$ requires $h\mid n$ together with the absence of all primes of $P_h=\{p\le y:a_p<k\}$ from $n/h$. The fundamental lemma of the linear sieve on the quotient window of length $T=H/h$ gives
$$
 \#\{n\in J:(\min(v_p(n),k))_{p\le y}=(a_p)\}
   =T\prod_{p\in P_h}(1-1/p)(1+o_{k,\delta}(1)).
$$
Sieve to level $T^{1/2}$, so the total multiple-count error is $O(T^{1/2})$. The ratio $\log(T^{1/2})/\log y\to\infty$ and the estimate $\prod_{p\in P_h}(1-1/p)\gg1/\log(2y)$ are uniform in $P_h$. Mertens' estimates give dimension one for all primes and hence the required upper bound for any subset. [Fundamental lemma of the sieve, §10.2](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf). Dividing the main term by $H$ gives the independent probability of the exact profile. Summing relative errors and controlling the tail by $h$ prove the claim.

### Transfer for polynomials depending on the small-prime price

Exterior labels $Q=\{p>y:w_p>0\}$ have costs $x_p=\log p/\log M$. Each admissible set $E$ has squarefree modulus $q(E)=\prod_{p\in E}p\le M$ and reciprocal weight $1/q(E)$. To each small profile $A'=(a_p)_{p\le y}$ assign a polynomial $G_{A'}$ on admissible monomials with coefficients $|c_{A',E}|\le C^{|E|}$ for fixed $C\ge1$, including $|c_{A',\varnothing}|\le1$. On any window $J$ of length $M$,
$$
 \frac1M\sum_{n\in J} G_{A'(n)}\left((1_{p\mid n})_{p\in Q}\right)
 =\mathbb E_{A'\text{ independent}}\sum_{E:q(E)\le M}\frac{c_{A',E}}{q(E)} +o_C(1).
$$
For $q(E)\le M^{1-\delta}$ apply the preceding lemma on $J/q(E)$: the small profile of $n=q(E)m$ agrees with the profile of $m$. The normalized error per monomial after dividing by $M$ is $o_{k,\delta}(1) C^{|E|}/q(E)$, including endpoint rounding. The total reciprocal norm is at most $\exp(CK_M)=O_C(1)$.

For $M^{1-\delta}<q(E)\le M$ the absolute contribution of the two sides is bounded by $3\sum C^{|E|}/q(E)$ since $\#\{n\in J:q(E)\mid n\}\le 2M/q(E)$. For $|E|>j$ bound the sum by the tail $\sum_{m>j}(CK_M)^m/m!$. For $|E|\le j$ at fixed $j$ group by all factors except the largest $p$ and write $b$ for the product of the others. The range $p$ is contained in the intersection of $[M^{(1-\delta)/j},M]$ with $(M^{1-\delta}/b,M/b]$, whose reciprocal mass is at most $O_j(\delta)+o_j(1)$ by Mertens: the minimum exponent is at least $(1-\delta)/j$ and the exponent width at most $\delta$. Summing over $b$ costs $O_C(1)$. Choose first $j$, then $\delta$, then $M$. This proves transfer for each fixed $k$.

### Joint estimate and removal of truncation

Replace exterior valuations by $1_{p\mid n}$ and small ones by $a_p=\min(k,v_p(n))$. The target penalty decreases. The total source loss divided by $M$ is at most
$$
 \sum_{p>y}\frac{1}{p(p-1)}
 +\sum_p\frac{p^{-k}}{p-1},
$$
so its limsup tends to zero as $k\to\infty$. Denote the small-prime price including the original constant by $T=t_0+\sum_{p\le y}w_p a_p$. Put $t=\min(T,1)$ and $W=\sum_{p\in Q}w_p1_{p\mid n}$. On the target,
$$
 (T+W-1)_+=(T-1)_++(t+W-1)_+,
$$
and on the source $(T+W-2)_+\le(T-1)_++(t+W-2)_+$. Although $T$ can be unbounded, the source mean of $T$ in the common term $(T-1)_+=T-t$ is at most the shifted mean by counts of multiples of $p^j$ for $j\le k$. The means of bounded $t$ differ by $o(1)$ by total variation. Hence the canonical mean of the common term exceeds its shifted mean by at most $o(1)$.

For each small profile with $t<1$ apply the minimal-set lemma in the appendix, restoring the original $w_p$. It supplies polynomials $H_t,V_t$ with coefficient base $32$, satisfying $H_t\le(t+W-1)_+$ everywhere and $V_t\ge(t+W-2)_+$ on admissible masks. For $K_M\le1+\eta_M$ the reciprocal difference is at most $\eta_M K_M\exp(2K_M)$ uniformly: one root bracket is at most $\eta_M e^{K_M}$ in units of the reciprocal product, and root mass totals at most $K_Me^{K_M}$. Here use $\eta_M=(K_M-1)_+=o(1)$. For $t=1$ one linear polynomial $H_t=V_t=W$ suffices. The canonical masks are admissible. Apply the transfer lemma to $V_t$ on the canonical window and $H_t$ on the shift. This proves the truncated comparison, and $k\to\infty$ finishes the proof.

At $t_0=0$, valuation-cover duality and upward rounding at a primal vertex at cost $\pi(M)=o(M)$ give $2n+o(M)$ positions covering all requirements on the chosen support, for every $A$. For $n\ge\rho M$ the error is $o(n)$. All prices without the exterior restriction $p>y$ require an additional argument.

## Appendix: finite certificate on minimal sets

### Statement

Suppose a finite label set $P$ has costs $x_i\in(0,1]$, probabilities $r_i\in(0,1)$ and prices $v_i\in[0,d]$ with $0<d\le1$. Write $x(B)=\sum_{i\in B}x_i$, $Y(B)=\sum_{i\in B}v_i$, $y_E(B)=1_{E\subseteq B}$ and $r(E)=\prod_{i\in E}r_i$. Monomials $y_E$ are admissible if $x(E)\le1$. On their linear span define $\mathcal R(y_E)=r(E)$. Put $K=\sum_i r_i$.

**Theorem.** If $K\le1$, there are polynomials $H,V$ on admissible monomials with zero constant terms such that
$$
 H(B)\le (Y(B)-d)_+\quad(B\subseteq P),\qquad
 V(B)\ge (Y(B)-d-1)_+\quad(x(B)\le1),\qquad
 \mathcal R(V-H)\le0 .
$$
The absolute coefficient at degree $j$ is bounded by $32^j$. In the arithmetic application $r_p=1/p$. The previous Theorem A on minimal sets of arbitrary order gave threshold $K\le1/2$ without further price restrictions. This theorem concerns the conditional slices of the signed transfer. The claim $g(n)\le (2+o(1))n$ additionally needs a bound for the remaining slices.

### Reduction to an antichain

Order labels by nondecreasing cost, breaking ties consistently. For $i\in P$ and $0<u\le v_i$ put $a=d+u-v_i>0$. Let $\mathcal F_i(u)$ consist of inclusion-minimal sets $D\subseteq\{j:j<i\}$ satisfying $v(D)\ge a$ and $x(D)\le(1-x_i)/2$. Write $X=P\setminus\{i\}$. For an antichain $\mathcal F=\mathcal F_i(u)$ introduce $f(C)=1_{\exists D\in\mathcal F:D\subseteq C}$ and $f^+(C)=1_{\exists D\in\mathcal F:D\subsetneq C}$ with $C\subseteq X$. We claim that
$$
 \sum_{i\in B}\int_0^{v_i} f(B\setminus\{i\})\,du\le(Y(B)-d)_+
$$
on the entire cube, and that
$$
 (Y(B)-d-1)_+\le\sum_{i\in B}\int_0^{v_i} f^+(B\setminus\{i\})\,du
$$
on admissible masks. Here $f,f^+$ depend on $i,u$.

For the first inequality telescope the hinge in increasing order. A root $D$ supplies the required price among the predecessors. For the other inequality split $B$ into two groups, assigning each label in decreasing order to the group of smaller accumulated cost. Every nonempty part $D'$ of either group satisfies $2x(D')-\max_{j\in D'}x_j\le1$. In the heavier final group the excess is bounded by the cost of the last label assigned to it, while twice the lighter group's cost is at most one. The function $2x(D')-\max_{D'}x_j$ is increasing under inclusion.

Denote the group price sums by $b_1,b_2$. We have
$$
 (b_1+b_2-d-1)_+\le
 [b_1-\max(d,1+d-b_2)]_++[b_2-\max(d,1+d-b_1)]_+ .
$$
At $b_2\le1$ the first term equals the left side, at $b_1\le1$ the second suffices, and at $b_1,b_2\ge1$ the sum is $b_1+b_2-2d$. Telescope increments in the first group in increasing order. When $s$ is the price of predecessors of $i$ in that group, level $u$ is counted if $s\ge a$ and $s+b_2\ge1+a$. By the cost bound on these predecessors together with $i$, they fit half the residual budget and thus contain a root $D$. Its minimality gives $v(D)-a<\min_{j\in D}v_j\le1$. The remaining labels $B\setminus(D\cup\{i\})$ therefore have price at least $s+b_2-v(D)>0$. The inclusion $D\subsetneq B\setminus\{i\}$ is strict. The same proof treats the second group.

### A minorant on the whole cube

Fix $i,u$ and the corresponding antichain $\mathcal F$ in $X$. If the antichain is empty use zero polynomials. For $E\subseteq X$ construct the graph with vertices $D\in\mathcal F$, $D\subseteq E$. Join $D_1,D_2$ if $D_1\cup D_2\subsetneq E$. Write $\beta(E)=\max(0,c(E)-1)$, where $c(E)$ counts the components. For $\beta(E)>0$ the union of two vertices in different components is $E$. Hence $x(E)\le1-x_i$.

Define
$$
 h=\sum_{D\in\mathcal F}y_D-\sum_{E\subseteq X}\beta(E)y_E .
$$
Then $h(C)\le f(C)$ for every $C$. Process the sets $E\subseteq C$ by increasing cardinality and add $\beta(E)$ edges between components to connect the indicated graph. In the growing graph on roots, after step $E$ all roots inside $E$ are connected if any are present. For every existing edge at step $E$ its endpoints were already connected at their own union, strictly smaller than $E$. The new edges at $E$ complete the connection. At the end the number of added edges is at least the number of roots contained in $C$ minus one. If there are no roots both sides vanish.

### A majorant for the difference

Choose any order in which to add roots $D$ to the antichain. Let $\mathcal G_D$ be the distinct inclusion-minimal differences $D'\setminus D$ for earlier roots $D'$. All are nonempty. Adding $D$ increases $\beta(E)$ by at most one, and only if $E=D\cup W$ for some $W\in\mathcal G_D$. Indeed, the new vertex must be isolated in the presence of an old vertex. Each old vertex $D'\subseteq E$ then satisfies $D'\cup D=E$, so $E\setminus D$ is a minimal difference.

For $D\subseteq C$ write $k_D(C)=|\{W\in\mathcal G_D:W\subseteq C\setminus D\}|$. The observation gives $\sum_{E\subseteq C}\beta(E)\le\sum_{D\subseteq C} k_D(C)$, where the sums over $D$ run over roots here and below. If $f^+(C)=1$, the first root contained in $C$ satisfies $k_D(C)=0$ and $C\setminus D\ne\varnothing$. Hence
$$
 f^+(C)-h(C)
 \le\sum_{D\subseteq C}\{-1+\max(1_{C\setminus D\ne\varnothing},\,k_D(C))\}.
$$

Write $S_D$ for labels occurring in the singleton members of $\mathcal G_D$ and $T_D$ for their complement $X\setminus(D\cup S_D)$. All other members of $\mathcal G_D$ lie entirely in $T_D$. For $m=|C\cap T_D|$ we have
$$
 \max(1_{C\setminus D\ne\varnothing},k_D(C))
 \le |C\cap S_D|+Q(m),
$$
where
$$
 Q(m)=m+\sum_{s\ge1}\left[-\binom m{2s}+(2s+1)\binom m{2s+1}\right].
$$
For $m=0,1,2,3$ the values of $Q$ are $0,1,1,3$. An antichain of subsets of size at least two has at most three members on three labels and at most one on two. For $m\ge2$ sum the even binomial coefficients and the odd coefficients weighted by their order to obtain $Q(m)=1+(m-2)2^{m-2}$. For $m\ge4$ this is at least $2^{m-1}$. An antichain has at most $2^{m-1}$ members, since it contains at most one subset from each pair differing by one fixed label.

Construct the polynomial
$$
 J_{i,u}=\left[\sum_{D\in\mathcal F} y_{D\cup\{i\}}
 \left(-1+\sum_{j\in S_D}y_j+
 Q\Big(\sum_{j\in T_D}y_j\Big)\right)\right]_{x\le1}.
$$
Brackets mean expansion in the Boolean basis followed by deletion of monomials of cost greater than one. The binomial coefficient of order $q$ in a sum of indicators expands over its $q$-subsets. Thus on admissible rows $J_{i,u}\ge y_i(f^+-h)$.

### Reciprocal moments

For fixed $i,u,D$ put $L=D\cup\{i\}$ and
$$
 b_L=\sum_{j\notin L:\,x(L\cup\{j\})\le1}r_j,\qquad
 e_q=\sum_{Z\subseteq T_D:\,|Z|=q,\ x(L\cup Z)\le1}r(Z).
$$
The inner bracket of $\mathcal R(J_{i,u})$ in units of $r(L)$ equals
$$
 -1+b_L+\sum_{s\ge1}\{-e_{2s}+(2s+1)e_{2s+1}\}.
$$
Double-counting admissible sets with a marked element gives $(q+1)e_{q+1}\le b_L e_q$. Under $b_L\le1$ every paired term is nonpositive. Hence the local condition $b_L\le1$ for all roots that occur suffices even for $K>1$. For $K\le1$ we obtain the quantitative bound
$$
 \mathcal R(J_{i,u})\le(K-1)\sum_{D\in\mathcal F}r(D\cup\{i\}).
$$

Finally take $H=\sum_i\int_0^{v_i} y_i h\,du$ and $V=H+\sum_i\int_0^{v_i} J_{i,u}\,du$. The root families are constant between finitely many thresholds, so these integrals are finite sums. The preceding signs give both pointwise inequalities and the reciprocal-moment bound. All monomials of $H$ are admissible by $\beta$. At fixed degree $j$ there are at most $j$ anchor choices, at most $2^j$ roots inside a given monomial, and each contributes a coefficient of absolute value at most $j+1$ to $J$. The graph correction $\beta(E)$ has coefficient at most $2^{|E|}$. For each anchor the integration range has length at most one. Thus $32$ is a common coefficient base for both polynomials.

Under global condition $K\le1$ the sign extends to the exact canonical source. Indeed a probability measure on admissible masks represents $\mathcal R$. Inversion gives its atom at an admissible $B$ as $r(B)\sum_q(-1)^q e_q^{(B)}$, where $e_q^{(B)}$ sums reciprocal products over $q$-element extensions of $Z$ with $x(B\cup Z)\le1$. By $(q+1)e_{q+1}^{(B)}\le K e_q^{(B)}$ every difference $e_{2s}^{(B)}-e_{2s+1}^{(B)}$, including $s=0$, is nonnegative. The masses sum to $\mathcal R(1)=1$, and the required moments follow by inverse summation. If $J_2$ exactly interpolates $(Y-d-1)_+$ on admissible masks, then $\mathcal R(J_2)\le\mathcal R(V)\le\mathcal R(H)$ already on the finite label set.

For uncapped prices $w_i$ and core price $t=1-d$ take $v_i=\min(d,w_i)$ and $b_i=(w_i-d)_+$ and add the same polynomial $\sum_i b_i y_i$ to $H,V$. This follows from $(t+\sum_Bw_i-1)_+=\sum_Bb_i+(Y(B)-d)_+$ and $(t+\sum_Bw_i-2)_+\le\sum_Bb_i+(Y(B)-d-1)_+$. When the original prices are at most one the stated coarse coefficient bound persists.
