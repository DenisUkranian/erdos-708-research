# A non-enumerative proof of the one-spare scalar comparison

The scalar step in [OneSpareUnion](../asymptotic_continuation_2026_12_02/OneSpareUnion.md) follows from a two-variable monotonicity argument and elementary endpoint inequalities. The arithmetic input is the canonical Bonferroni bound and the shifted Selberg bound already proved there. Lean checks the full scalar proof in [OneSpareScalar.lean](OneSpareScalar.lean), under `Erdos708.OneSpareScalar.one_spare_with_reserve`.

In an interval of length $H$, let the lights be any prime set in $(Y,\sqrt H]$, where $Y\to\infty$, and let the possible spares be any prime set in $(\sqrt H,H]$. The number of integers in an arbitrary shifted length-$H$ interval divisible by a light exceeds the number of integers in $[1,H]$ divisible by both a light and a spare by at least $H\min(\lambda,1)/200-o(H)$ uniformly. Here $\lambda$ is the light reciprocal mass. The two count estimates in the cited proof reduce this to the following inequality.

Let $\lambda\ge s\ge0$, where $\lambda$ is the light reciprocal mass and $s$ counts only lights at most $H^{1/4}$. Let
$$
 A=\frac{203}{500},\quad B=\frac{67}{500},\quad C=\frac{31}{200},\quad
 D=B+C=\frac{289}{1000},\quad u=\min(s,1),\quad h=\frac{u^2}{2}-\frac{u^3}{6},
 \qquad g_\delta(s)=u-2(h-\delta)_+ .
$$
The rational canonical upper bound and shifted lower bound are
$$
 S(\lambda,s)=A\min(\lambda,1)+B g_{(s-1)_+}(s)+C g_{(\lambda-1)_+}(s),
 \qquad
 T(\lambda,s)=1-\frac{1}{1+\lambda+s^2/2+(s-A)_+^3/6}.
$$
We prove $T(\lambda,s)-S(\lambda,s)\ge\min(\lambda,1)/200$ for all $\lambda\ge s\ge0$.

Write $T=1-1/F$ with $F>0$. For fixed $s$, it suffices to show $F(1-S-\min(\lambda,1)/200)\ge1$. The first factor is affine increasing in $\lambda$. The second is affine decreasing on each piece with endpoints at $s$, $1$, and $1+h$ which belong to the domain. Their product is a concave quadratic on each piece, so it suffices to check the endpoints. Past the last endpoint $S$ is constant, and $T$ increases. This reduces the comparison to the cases below.

**When $0\le s\le1$ and $\lambda=s$.** We have $h\ge s^2/3$, so
$$
 S(s,s)\le (A+D)s-2Ds^2/3.
$$
Also $T(s,s)\ge(s+s^2/2)/(1+s+s^2/2)$. For $s>0$, multiplication by the positive denominator and cancellation of $s$ show that the latter lower bound exceeds the upper bound on $S$ because
$$
 1+s/2-(1+s+s^2/2)(A+D-2Ds/3)
 =\frac{61}{200}-\frac{7s}{3000}-\frac{929s^2}{6000}+\frac{289s^3}{3000}
 \ge \frac{887}{6000}.
$$
Thus the difference is at least $(887/6000)s/(1+s+s^2/2)\ge s/200$. At $s=0$ both expressions are zero.

**When $0\le s\le1$ and $\lambda=1$.** The bounds are
$$
 T(1,s)\ge\frac12+\frac{s^2}{10},\qquad
 S(1,s)\le A+D s-\frac{2D}{3}s^2.
$$
For the first, omit the cubic term in $T$ and use $s^2\le1$ in the denominator of its increment over $1/2$. The difference is at least
$$
 \frac{47}{500}-\frac{289}{1000}s+\frac{439}{1500}s^2>0.
$$
The polynomial is at least $1/200$ on the whole real line by completing the square.

**When $0\le s\le1$ and $\lambda=1+h$.** The lower bound $h\ge s^2/3$ gives
$$
 T(1+h,s)\ge 1-\frac1{2+5s^2/6}\ge\frac12+\frac5{34}s^2,\qquad
 S(1+h,s)=A+D s-2Bh\le A+D s-\frac{2B}{3}s^2.
$$
The resulting difference is at least
$$
 \frac{47}{500}-\frac{289}{1000}s+
 \left(\frac5{34}+\frac{67}{750}\right)s^2>0.
$$
The same positive margin holds here. For both quadratics subtract $1/200$ from the constant term, use the common lower bound $c\ge47/200$ on the quadratic coefficient, and note $4(47/500-1/200)(47/200)>(289/1000)^2$.

**When $s\ge4/3$.** The largest possible $S$ is $A+B+C=139/200$. The denominator in $T$ is at least
$$
 1+\frac43+\frac89+\frac{(9/10)^3}{6}=\frac{29}{9}+\frac{243}{2000}>\frac{10}{3},
$$
since $s-A\ge4/3-A>9/10$. Thus $T-S>7/10-139/200=1/200$.

**When $1\le s\le4/3$.** It remains to check $\lambda=s$ and $\lambda=4/3$. Along these two segments the respective expressions for $S$ are $A+D(2s-5/3)$ and $A+B(2s-5/3)+C$. Both have greater slope than the corresponding secant slopes of $T$. Indeed, for $1\le s\le t\le4/3$ we have
$$
 (t^2-s^2)/2\le(4/3)(t-s),\qquad
 ((t-A)^3-(s-A)^3)/6\le(t-s)/2,
$$
where the latter follows by factoring the difference of cubes and using $0\le s-A\le t-A\le1$.

Along $\lambda=s$ we have $F\ge5/2$. The increment of $F$ is at most $(17/6)(t-s)$, including the linear increment $t-s$. Hence
$$
 T(t,t)-T(s,s)=\frac{F(t,t)-F(s,s)}{F(t,t)F(s,s)}
 \le \frac{34}{75}(t-s)<2D(t-s)\qquad(t>s).
$$
Along $\lambda=4/3$ we have $F\ge17/6$ and its increment is at most $(11/6)(t-s)$, so the corresponding slope of $T$ is at most $66/289<2B$. In both cases $T-S$ decreases toward its value greater than $1/200$ at $s=4/3$. This completes the scalar proof.

The count bounds apply uniformly for $\lambda\le3$ by the argument in the cited proof. If $\lambda>3$, choose a subset of lights of reciprocal mass $3+o(1)$, possible since each reciprocal is at most $1/Y$. Cauchy–Schwarz and the first two shifted hit moments give a shifted hit proportion at least $3/4-o(1)$. The whole canonical spare count has proportion at most $\log 2+o(1)$. This also gives the asserted margin for $\lambda>3$.

The result pays a source crossing formed by one large spare and one qualifying light against the target's single light hit. For arbitrary prices the full two-threshold comparison still requires controlling crossings that need several companions and combining their charges within one target budget.
