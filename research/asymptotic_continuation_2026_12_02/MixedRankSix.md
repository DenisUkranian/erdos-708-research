# A common hinge certificate through feasible rank six

Let the finite label universe have costs $x_i\in(0,1]$ and prices $w_i\in[0,1]$. Write $x(B)=\sum_{i\in B}x_i$, $W(B)=\sum_{i\in B}w_i$, and $y_D(B)=1_{D\subseteq B}$.

**Theorem.** Suppose every feasible mask, meaning $x(B)\le1$, has at most six labels. For each $d\in[0,1]$, there is one multilinear polynomial $G$ supported on feasible nonempty monomials such that
$$
G(B)\le(W(B)-d)_+\quad\text{for all } B,
\qquad
G(B)\ge(W(B)-d-1)_+\quad\text{for every feasible }B.
$$

It suffices to prove the result for $d=1$. For $d=0$ use the linear load. For $0<d\le1$, write $w_i=d v_i+r_i$ with $v_i=\min(w_i/d,1)$ and $r_i=(w_i-d)_+$. On a mask let $V=\sum v_i$ and $R=\sum r_i$. The upper hinge is exactly $R+d(V-1)_+$ because $R>0$ implies $V\ge1$. The lower hinge is at most $R+d(V-2)_+$ because $d\le1$. Add the linear remainder to $d$ times the certificate for the normalized prices $v_i$.

## Rootwise baseline

Order the universe by increasing cost with a fixed tie-break. At a root $q$ with price $t=w_q>0$, let
$$
C_q=\{i<q:2x_i+x_q\le1\},\qquad
E_q=\{\{i,j\}:i<j<q,\ 2(x_i+x_j)+x_q\le1\}.
$$
Every pair in $E_q$ lies in $C_q$. Put $F(V)=\min(t,(V+t-1)_+)$, $u_i=F(w_i)/t$, and $v_{ij}=(F(w_i+w_j)/t-u_i-u_j)_+$. When $q\in B$, use the term
$$
\frac{P_q(B)}{t}
=\frac35\sum_{i\in C_q\cap B}u_i
 -\frac3{10}\sum_{\{i,j\}\subseteq C_q\cap B}u_i u_j
 +\frac{5-n}{10}\sum_{\substack{\{i,j\}\in E_q\\i,j\in B}}v_{ij},
\qquad n=|C_q\cap B|.
\tag{1}
$$
Set $P_q(B)=0$ when $q\notin B$ or $t=0$. Let $P=\sum_q P_q$. Since $n$ is linear in the indicators, the last term only adds monomials of the form $y_{\{q,i,j\}}$ or $y_{\{q,i,j,k\}}$ with $\{i,j\}\in E_q$ and $k\in C_q$. Their costs fit because $x_i+x_j$ and $x_k$ are each at most $(1-x_q)/2$. The other monomials fit by the definition of $C_q$.

For the target inequality at a present positive-price root, let $V$ be the load of all present predecessors and $z=F(V)/t$. Put $U=\sum_{i\in C_q\cap B}u_i$. If $z<1$, then $U\le z$. Indeed $tu_i=(w_i+t-1)_+$, and summing the positive excesses pays the nonpositive term $t-1$ at least once whenever there is a positive excess. In this case $v_{ij}\le z-u_i-u_j$ because $F$ is nondecreasing and $u_i+u_j\le U\le z$. When $n\le5$, set $\gamma=(5-n)/10\ge0$. Drop the negative product term and extend the pair sum bound to all pairs to obtain
$$
 P_q(B)/t\le \gamma\binom n2 z+(3/5-\gamma(n-1))U.
$$
For $n=0$ the root is zero. For $1\le n\le5$ the right side is at most $z$: at $U=0$ and $U=z$ its coefficients of $z$ are, respectively, $\gamma\binom n2$ and $3/5+\gamma(\binom n2-(n-1))$, both at most one.

When $z=1$ and $n\le5$, use $v_{ij}\le(1-u_i)(1-u_j)$. With independent Bernoulli variables of means $u_i$ and sum $K$, equation (1) is bounded above by the expectation of
$$
A(K)+\gamma\binom{n-K}{2},\qquad A(k)=\frac{3k(5-k)}{20}.
$$
For $0\le k\le n\le5$ this expression is at most one. The two finite target checks are in [MixedRankSix.lean](MixedRankSix.lean). Finally, for $n>5$ the synergy coefficient is negative. The first two terms equal $\mathbb E A(K)$, which is at most $\mathbb P(K>0)\le\min(1,U)\le z$, using $A(k)\le 1_{k>0}$ for every integer $k\ge0$.

Thus, at every root,
$$
P_q(B)\le F(V)=(V+t-1)_+-(V-1)_+.
$$
Summing proves that the slack $S(B)=(W(B)-1)_+-P(B)$ is nonnegative and nondecreasing when later labels are appended to a prefix. On any feasible mask with at most six labels, every root has $n\le5$. There $A(K)\ge0$ and the synergy term is nonnegative, so each root term is nonnegative.

## Source payment through rank five

Write the labels of a feasible mask in cost order. Every root except the last sees all its predecessors in $C_q$, since a later label has cost at least as large as each predecessor's. At the last root the same argument uses the penultimate label as a spare for every earlier predecessor, so at most the penultimate label is missing.

For ranks three and four, retain the actual predecessor counts and drop all pair synergies. For rank five, write $a,b,c,d,e$ for the labels, using $x_a,\ldots,x_e$ for their costs. The pair $ab$ is half-budget eligible at $c$ because $x_d+x_e\ge x_a+x_b$. At each of $d,e$ both $ab$ and $ac$ are eligible by comparing the pair's cost with that of the two spare labels. If $bc$ is eligible at $e$, it is also eligible at $d$, since $x_d\le x_e$. Otherwise $ad$ is eligible at $e$: the pair costs $x_b+x_c$ and $x_a+x_d$ sum to at most $1-x_e$, so at least one is at most $(1-x_e)/2$. If $d\notin C_e$, then $2x_d+x_e>1\ge x_a+x_b+x_c+x_d+x_e$, giving $x_d>x_a+x_b+x_c$. Thus $x_a+x_d>x_b+x_c$, and $bc$ is eligible at both $d,e$. We may drop all other synergies since their coefficients are nonnegative. Lean checks the cost inequalities for the rank-five cases. The retained data are exactly these seven cases.

| Rank | Predecessor counts | Retained pairs, by root |
| --- | --- | --- |
| 3 | $(0,1,1)$ or $(0,1,2)$ | None |
| 4 | $(0,1,2,2)$ or $(0,1,2,3)$ | None |
| 5 | $(0,1,2,3,3)$ or $(0,1,2,3,4)$ | $c:ab$, $d:ab,ac,bc$, $e:ab,ac,bc$ |
| 5 | $(0,1,2,3,4)$ | $c:ab$, $d:ab,ac$, $e:ab,ac,ad$ |

We prove the retained baseline is at least $W-2$ whenever $W\ge2$. For a root of positive price $t$ define $e_i=(w_i+t-1)_+$ on its retained predecessors and $s=\sum_i e_i$. For $k$ positive excesses, Cauchy–Schwarz gives $\sum_{i<j}e_i e_j\le (k-1)s^2/(2k)$, with the bound zero if $k=0$. Write $\widetilde v_{ij}=(F(w_i+w_j)-e_i-e_j)_+$. The contribution of the root is at least
$$
\frac1{10}\left(6s+(5-n)\sum_{\text{retained pairs}}\widetilde v_{ij}
         -\frac{3(k-1)s^2}{2kt}\right).
\tag{2}
$$
Use $k=1$ if there are no positive excesses, and set (2) to zero when $t=0$.

For each case, subdivide its price cube on $W\ge2$ along the pair sums $w_i+w_j=1$ and the sums $w_i+w_j+w_q=1,2$ for retained synergies. Include all coordinate endpoints and $W=2$ as boundary hyperplanes. Each $e_i$ is affine on a closed cell. The same holds for $\widetilde v_{ij}$. If $w_i+w_j\le1$, then $F(w_i+w_j)=(w_i+w_j+t-1)_+\ge e_i+e_j$, so the single triple cut at one suffices. If $w_i+w_j\ge1$, then $F(w_i+w_j)=t$. When at most one of $e_i,e_j$ is positive, $t-e_i-e_j\ge0$. When both are positive, the synergy is $(2-w_i-w_j-t)_+$. This explains the other triple cut.

On any full-dimensional cell with $W\ge2$, fix each $k$ according to its interior. Extend (2) to the closed cell using this fixed $k$. The extension remains a lower bound, since the number of positive excesses can only decrease on a boundary. It is concave because the quadratic-over-linear function $s^2/t$ is jointly convex for $t>0$. The extension is continuous at $t=0$ by $0\le s\le nt$. Therefore the sum of (2) minus $W-2$ is concave on each cell and attains its minimum at some vertex. The full-dimensional cells' closures cover the domain. At a vertex we may count $w_i+t=1$ as active since increasing $k$ can only weaken (2).

Each vertex solves a square invertible system of at most five variables with a $0$–$1$ matrix and integer right-hand side. By Cramer's rule its coordinates have a common denominator dividing the determinant. To bound this determinant, append an identity block to obtain a $5\times5$ matrix $A$ with the same determinant. Embed it in a $6\times6$ matrix with first row and column all ones and remaining block $J-2A$, where $J$ is the all-one matrix. Subtract the first row from each other row. Its absolute determinant is $32|\det A|$, while Hadamard's inequality gives the bound $6^3=216$ on that same determinant. Hence $|\det A|\le6$. The grids with denominators $4,5,6$ already contain every grid with denominator $1,2,3$.

The three Lean grid theorems use `native_decide` to check (2) summed over roots against $W-2$ at all points $W\ge2$ on those grids. The arithmetic uses integer numerators and positive denominators. With price numerators $T_i$ and common denominator $D$, each root contribution multiplied by $10D$ is evaluated as a fraction with denominator $2kT_q$ when $T_q>0$. The test compares the sum against $10(\sum_i T_i-2D)$. The independent [Python replay](check_mixed_rank_six.py) uses exact fractions and also checks the three smaller grids. This proves $P(B)\ge(W(B)-2)_+$ in ranks three through five. Nonnegativity covers ranks zero through two and all cases with $W(B)\le2$.

## Recover the first-five slack on rank six

For each five-label set $D$ put $r=\max D$, $R_D=1-x(D)$, and $L_D=\{i<r:i\notin D\}$. Include only terms with $R_D\ge x_r$. From [ParityHinge.md](ParityHinge.md), the bounded-budget emptiness polynomial $H_{R_D}$ has support of cost at most $R_D$, equals one at the empty mask, is nonpositive on every nonempty mask, and equals zero on every feasible singleton. It applies to $L_D$ because each of its labels costs at most $x_r\le R_D$.

Set
$$
G(B)=P(B)+\sum_{\substack{|D|=5\\R_D\ge x_r}}
           S(D)y_D(B) H_{R_D}(B\cap L_D).
$$
All combined monomials are feasible. On any target every false-prefix term is nonpositive. At most one true-prefix term contributes, for the actual first five labels $D$, and $S(D)\le S(B)$. Hence $G(B)\le(W(B)-1)_+$.

On any feasible mask of rank at most six, a false candidate with $D\subseteq B$ skips at most a singleton, and that singleton fits the residual budget by feasibility of $B$. Thus these terms vanish. On ranks at most five any true term is nonnegative, which preserves the baseline bound. On a feasible mask of rank six the actual first five labels pass the guard since the sixth costs at least $x_r$. The last baseline root is nonnegative and the full slack of the first five labels is recovered. The result is at least $(W(D)-1)_+\ge(W(B)-2)_+$ because the sixth price is at most one. This proves the theorem.

## Arithmetic consequence

In the [compatible moment transfer](MomentRoute.md), take $x_p=\log p/\log M$. With external primes $p>M^{1/7}$ there are no feasible external masks of size seven. The proof in [FiveRank.md](FiveRank.md) for an arbitrary subpower core, zero intermediate prices, and bounded external reciprocal mass now applies with the cutoff $M^{1/7}$. It gives the two-to-one hinge comparison up to $o(M)$ uniformly in the shift. There is no lower price cutoff in this class.

More explicitly, fix $\rho,\delta>0$ and suppose $n/M\ge\rho$ and $\tau(A,I)\ge(2+\delta)n$ along a sequence with $M\to\infty$. For every subpower core cutoff $y$, optimal dual prices obey
$$
\sum_{y<p\le M^{1/7}}\frac{w_p}{p-1}\ \,\ge\,\ \delta\rho-o(1).
$$
Indeed, LP rounding costs $o(M)$ at positive density. Delete precisely the displayed intermediate prices and apply the new class comparison to bound the remaining dual objective by $2n+o(M)$. This deletion decreases the target penalty, and the canonical source loses at most $\sum_{y<p\le M^{1/7}} w_p\sum_{k\ge1}\lfloor M/p^k\rfloor$, which is at most $M$ times the displayed mass.

The unrestricted finite-certificate route still requires a proof at arbitrarily large ranks. The Lean file verifies the finite grid, the finite target constants, and the linear cost inequalities for the rank-five cases. The concavity argument, the prefix construction, and the analytic transfer have written proofs.
