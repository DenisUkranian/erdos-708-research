# Exact covers with two positions per row under a condition on the largest prime factors

**Theorem.** For all sufficiently large $M$, let $A\subseteq[2,M]\cap\mathbb Z$ and suppose that for every $a\in A$ its two largest prime factors $p(a)\le q(a)$, counted with multiplicity, satisfy
$$
p(a)>M^{1/8},\qquad q(a)\ge M^{0.48},\qquad p(a)q(a)\ge M^{3/4}. \tag{A}
$$
Then every interval $I$ of $M$ consecutive integers contains a set $B\subseteq I$ with $|B|\le2|A|$ and $\prod_{a\in A}a\mid\prod_{b\in B}b$.

The set $A$ may be any subset of the admissible rows, including one of positive density and with arbitrary concentration of cofactors. For example (A) covers all rows with $p\ge M^{0.30}$ and $q\ge M^{0.48}$, and all those with $p>M^{1/8}$, $q\ge\sqrt M$ and $p^2q>M$. The two families may occur together in $A$. The first includes the example from `WeightedGraph_RU.md` in which the earlier random-marking method left a deficit of at least $0.87|A|$ for every fixed modulus. The unrestricted asymptotic outside (A) remains open.

## 1. The linear sieve on every target window

We may take $I$ positive: use a singleton cover if zero is present and reflect a negative interval. Dividing the multiples of $d$ in $I$ by $d$ gives a quotient window of the form $(u,u+X]\cap\mathbb Z$ with $X=M/d$, since $I$ originally has the form $(u_0,u_0+M]\cap\mathbb Z$.

Let $N(X,Z)$ denote the number of integers in such a window of length $X$ divisible by no prime $\le Z$. Write $s=\log X/\log Z$. We use the standard dimension-one linear sieve bounds
$$
 (e^{-\gamma}f(s)-o(1))\frac{X}{\log Z}\le N(X,Z)
 \le(e^{-\gamma}F(s)+o(1))\frac{X}{\log Z}, \tag{1}
$$
where $\gamma$ is Euler's constant. Both errors are uniform in the shift and for $\log_M X,\log_M Z$ in fixed compact subintervals of $(0,\infty)$ in the ranges under consideration, $s>2$. Indeed choose sieve level $X/(\log X)^C$ with a sufficiently large fixed $C$. The counting error for each squarefree divisor is at most one, giving total remainder $o(X/\log Z)$. Replacing the sieve parameter by $s=\log X/\log Z$ incurs $o(X/\log Z)$ by continuity of the sieve functions and Mertens' formula.

Use $e^{-\gamma}f(s)=2\log(s-1)/s$ for $2\le s\le4$, $e^{-\gamma}F(s)=2/s$ for $1\le s\le3$, and the facts that $f$ is nondecreasing and $F$ nonincreasing. This gives
$$
\begin{array}{ll}
e^{-\gamma}f(s)>0.54 & (s\ge3.84),\\
e^{-\gamma}f(s)>0.545 & (s\ge4),\\
e^{-\gamma}F(s)<0.705 & (s\ge2.84),\\
e^{-\gamma}F(s)\le 2/3 & (s\ge3).
\end{array} \tag{2}
$$
For example at $s=3.84$ the lower bound follows from $\log(s-1)=\log(71/25)$ using the first three terms of the series $\log((1+t)/(1-t))=2\sum_{j\ge0}t^{2j+1}/(2j+1)$ at $t=23/48$. For $s=4$ use $t=1/2$ similarly. The rational checks appear in `ColoredProfiles.lean`.

## 2. Exact cofactor profiles

For each row write $k=a/(pq)\le M^{1/4}$. Put $Y=M^{1/8}$ and $\mathcal R=\{r\text{ prime}:M^{1/8}<r\le M^{1/4}\}$. The $Z$-smooth part of an integer is its full divisor supported on primes $\le Z$, including their valuations.

If $k$ is $Y$-smooth its profile has label $h=k$. Its bank consists of target positions whose exact $Y$-smooth part is $h$. These banks are pairwise disjoint. Within a profile the bank for prime $p$ adds the restriction $hp\mid b$. By $p>Y$ after division by $hp$ it suffices to forbid primes $\le Y$. For a bank with label $p$ take $X=M/(hp)\ge q\ge M^{0.48}$, and for the full bank take $X=M/h\ge M^{3/4}$ if the profile has a source row. Put $x=\log_M X$. Then $s=8x\ge3.84$ and (1)–(2) give the pre-coloring lower bound
$$
(4.32x-o(1))X/\log X. \tag{3}
$$

If $k$ is not $Y$-smooth, $k$ contains exactly one prime $r\in\mathcal R$ with exponent one, because the product of two primes $>M^{1/8}$ strictly exceeds $M^{1/4}$. Write $k=rh$ and $v=\log_M r$, and put
$$
w=\max(0.01,1/4-v),\qquad Y_r=M^w,\qquad t=8(v-1/8)\in[0,1].
$$
Then $h\le M^{1/4}/r\le Y_r$ and $w\le1/8$. The target bank for profile $(r,h)$ consists of positions whose smallest prime factor from $\mathcal R$ equals $r$ and whose exact $Y_r$-smooth part equals $h$. Profiles with different $r$ or different $h$ at the same $r$ are pairwise disjoint. The target valuation at $r$ can be any positive integer.

For the bank of label $p$ divide the multiples of $hrp$ by $hrp$ and forbid in the quotient all primes $\le Y_r$ and the primes $r'\in\mathcal R$ with $r'<r$. As $p$ is the second largest factor of the source row, $p\ge r$ and it is not one of the forbidden smaller primes in $\mathcal R$. When $p=r$ require divisibility by $hr^2$ with no additional restriction on the exponent of $r$. For the full bank divide by $hr$. In both cases $x=\log_M X\ge0.48$, and for the full bank $x\ge3/4$.

If $0\le t\le0.08$ then $w=(1-t)/8$, the lower bound for the number of $Y_r$-rough quotients uses $x/w\ge3.84$, and the sieve parameter for the excluded multiples $r'$ is at least
$$
\frac{x-\log_M r'}{w}\ge\frac{x-v}{w}\ge 1+\frac{0.23}{w}\ge2.84.
$$
If $t\ge0.08$ and $w=(1-t)/8$, then $w\le0.115$, whence $x/w\ge4$ and $(x-\log_M r')/w\ge3$. For $w=0.01$ these last two bounds hold as well because $x-\log_M r'\ge0.23$.

From the total number of $Y_r$-rough quotients subtract the number of $Y_r$-rough multiples of each forbidden $r'$. Dividing by a fixed $r'$ gives a window of length $X/r'$ and preserves $Y_r$-roughness. By (1), (2) and Mertens' formula the bank has lower bound
$$
\left(a-b\log(1+t)-o(1)\right)\frac{X}{w\log M},\qquad
(a,b)=
\begin{cases}
(0.54,0.705), & 0\le t\le0.08,\\
(0.545,2/3), & t>0.08.
\end{cases} \tag{4}
$$
Indeed $\sum_{r'<r,, r'\in\mathcal R}1/r'=\log(v/(1/8))+o(1)=\log(1+t)+o(1)$ uniformly because the endpoints lie in a fixed range of positive powers. This sum is bounded, so accumulating the sieve errors retains the error $o(1)$ in brackets.

For $t\le0.08$ the estimate $\log(1+t)\le t$ gives $a-b\log(1+t)\ge0.524(1-t)$. In the remaining range,
$$
0.545-\tfrac23\log(1+t)\ge0.524(1-t). \tag{5}
$$
For $t\le2/5$ use $\log(1+t)\le t-t^2/2+t^3/3$ and $t^3\le(2/5)t^2$. Lean verifies positivity of the remaining quadratic by completing the square. For $t\ge2/5$ the tangent $\log(1+t)\le128/375+(5/7)(t-2/5)$ suffices by concavity and the cubic upper approximation at $t=2/5$. When $w=0.01$ the left side of (5) itself exceeds $0.545-(2/3)(3/4)=0.045>4.192\cdot0.01$ since $\log2<3/4$. In either case dividing (4) by $w$ gives the uniform pre-coloring lower bound
$$
(4.192x-o(1))X/\log X. \tag{6}
$$

## 3. Separating, filling and repairing the banks

Independently assign one of two colors to each target position with probabilities $1/2$ and $1/2$. Keep the first color for profiles $h$ and the second for $(r,h)$. By (3) and (6) each bank used has size $\gg M^{0.48}/\log M$ and their number is polynomial in $M$, since each is determined by at most three integers $\le M$. The Chernoff and union bounds give a coloring retaining at least $0.498$ positions of the required color in every bank. The restricted profiles are pairwise disjoint.

For every bank with label $p$ the colored size exceeds $(1+\delta)X/\log X$ with fixed $\delta>0$ for large $M$, since $0.498\cdot4.192\cdot0.48>1$ suffices. For a source row of fixed profile and $p$ only the prime $q\le X$ remains to be chosen. The prime number theorem thus shows the bank can meet all demand for this label.

For the capacity of the full bank, fix a cofactor $k$, with length $X=M/k$ and $x=\log_M X\in[3/4,1]$. The smaller factor in a source row of shape $kpq$ satisfies $p\le\sqrt X$, and $q\ge M^{0.48}$ also gives $p\le X/M^{0.48}$. Thus the number of rows of the profile is at most
$$
\sum_{M^{1/8}<p\le M^{\min(x/2,x-0.48)}}\pi(X/p)
\le\left(G(x)+o(1)\right)\frac X{\log X},\qquad
G(x)=\int_{1/8}^{\min(x/2,x-0.48)}\frac{x}{u(x-u)}\,du. \tag{7}
$$
The prime number theorem permits uniform replacement of $\pi(X/p)$ by $(1+o(1))X/(p\log(X/p))$. Equation (7) then follows from Mertens' formula and partial summation using a uniformly bounded weight and derivative. For $x\le0.96$ the integral is $\log((x-0.48)(x-1/8)/(0.48/8))$, and $G(x)/x$ increases since $xG'(x)>2>G(x)$. For $x\ge0.96$ the integral is $\log(8x-1)\le\log7$. Thus throughout the range $G(x)/x\le(\log7)/0.96<2.05$. The last constant follows from $\log7<1.96$ using the first seven exponential series terms. By (3) and (6) the colored bank contains more than $(2.05x+o(1))X/\log X$ positions since $0.498\cdot4.192>2.05$, giving one for each source row of the profile.

Suppose the profile contains $n_h$ source rows. For each label $p$ select as many distinct positions in its colored bank as there are rows with that label. The sample sizes sum to $n_h$; their union contains at most $n_h$ positions. Fill the union with other positions from this same colored profile up to exactly $n_h$, using (7). Each position is divisible by the fixed cofactor $k$. On a position selected for label $p$ the exponent of $p$ exceeds the exponent of $p$ in $k$ by at least one, by $kp\mid b$. Thus the product of the $n_h$ positions is divisible by the product of all $kp$ of the profile, even if $p=r$ or a position is selected for several distinct labels. Positions in distinct profiles are disjoint. The product of all $n$ selected positions is therefore divisible by $\prod_{a\in A}a/q(a)$.

One unit of the valuation at prime $q(a)$ remains for each row. For every prime $\ell$ the total valuation on $I$ dominates that on $[1,M]$, since $I$ contains at least $\lfloor M/\ell^j\rfloor$ multiples of every power $\ell^j$. While the selected product has deficient valuation at $\ell$ select a new multiple of $\ell$ from $I$. Such a multiple exists while the deficit persists. Each addition reduces the total deficit by at least one. Initially it is at most $n$, so after at most $n$ additions we obtain a cover of size at most $2n$. □

`ColoredProfiles.lean` verifies the rational constants, polynomial estimates in (5), and the finite capacity in the filling step. The analytic proof uses the linear sieve, Mertens' formula, the prime number theorem and the Chernoff bound.
