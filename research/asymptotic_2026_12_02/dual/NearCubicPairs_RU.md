# Two positions per source element with arbitrary cofactors of two primes near the cube root

**Theorem.** Suppose $M$ is sufficiently large, $A\subseteq[2,M]\cap\mathbb Z$, and every $a\in A$ has two largest prime factors $p<q$ in the ranges
$$
M^{0.33}<p\le M^{0.331},\qquad M^{0.34}\le q\le M^{0.3402}.
$$
Then $\tau(A,I)\le 2|A|$ for every interval $I$ of $M$ consecutive integers. The cofactor $a/(pq)$ may have arbitrary factorization, prime exponents and divisor concentration. Positive densities occur: the full set of multiples of these $pq$ has limiting density $\log(331/330)\log(1701/1700)>0$ since the pair is unique and the number of pairs is $o(M)$. Throughout, $p^2q>M$.

### 1. Splitting cofactors and three pools of positions

It suffices to consider positive intervals. One position suffices for an interval containing zero, and negative intervals can be reflected. For each source element put $k=a/(pq)<M^{0.33}$. Call the element smooth if all prime divisors of $k$ are at most $M^{0.12}$. Otherwise take the largest prime divisor $r$ of $k$ and put $h=k/r$. Then
$$
M^{0.12}<r<M^{0.33},\qquad h\le M^{0.21},\qquad a=h q\cdot p r.
$$
The factor $r$ occurs once in $pr$, with any remaining powers of that prime retained in $h$.

Independently assign each target position one of three colors with probabilities $0.85,0.07,0.08$. Use the first color for primary representatives of smooth elements, the second for primary representatives of the other elements, and the third for pairs $pr$.

For a smooth element take the profile indexed by $k$, consisting of positions with exact $M^{0.12}$-smooth part $k$. Mark prime $p$ within this profile by using multiples of $kp$ there. For the remaining elements the profile indexed by $h$ has exact $M^{0.21}$-smooth part $h$ and the marked prime is $q$. Within a color, distinct smooth parts give disjoint pools. Dividing the marked pool by $kp$ or $hq$ leaves the requirement that the quotient be rough at the corresponding threshold, since the marked prime exceeds that threshold. For the full pool divide only by the fixed smooth part.

The lower linear sieve below gives $\gg M^{0.34}/\log M$ available positions in each of these pools before coloring. For the pool of multiples of $pr$ there are between $M/(pr)-1$ and $M/(pr)+1$ positions before coloring, and $pr\le M^{0.661}$. By the Chernoff bound we can retain simultaneously at least a fraction $0.84$ of the first color or $0.065$ of the second color respectively in every pool, and at least $0.075 M/(pr)$ positions of the third color in every required pool of multiples of $pr$. Indeed, the number of pools is polynomial in $M$, the deviation of the fraction from its mean is bounded away from zero, and the failure probability for each pool is exponentially small in its size. Fix such a coloring.

### 2. Primary representatives

On a positive interval of real length $X$, let $N(X,Y)$ count the integers with no prime divisor $\le Y$. Uniformly in the shift, the lower linear sieve gives
$$
 N(X,Y)\ge (e^{-\gamma}f(s)-o(1))\frac{X}{\log Y},\qquad s=\frac{\log X}{\log Y},
$$
where $e^{-\gamma}f(s)=2\log(s-1)/s$ for $2\le s\le4$, and $f$ is nondecreasing. All lengths and thresholds used here grow as positive powers of $M$. The sieve level can be taken as $X/(\log X)^C$ with $C$ a sufficiently large fixed constant, since the error in counting multiples of each divisor is at most one. Mertens' formula and continuity of $f$ yield this normalization with uniform error.

In the first color the interval for the required label $p$ has length $X=M/(kp)\ge q\ge M^{0.34}$. At threshold $M^{0.12}$ the parameter satisfies $s\ge17/6$, so the colored pool contains at least
$$
(0.84\cdot 2\log(11/6)-o(1))X/\log X>(1+\delta)X/\log X
$$
for some constant $\delta>0$. With $(k,p)$ fixed, the source elements differ only in the prime $q\le X$, hence their number is at most $\pi(X)$ and fits in the pool. The same estimate holds for the whole pool $X=M/k$. Its number of source elements is at most $\sum_{p\in P,,p\le\sqrt X}\pi(X/p)$, where $P$ denotes the allowed range. By the prime number theorem and Mertens' estimate, this is at most $(2\lambda_P+o(1))X/\log X$, $\lambda_P=\sum_{p\in P}1/p<0.0031$, which also fits.

In the second color, $X=M/(hq)\ge pr\ge M^{0.45}$ for each required label $q$. At threshold $M^{0.21}$ the parameter satisfies $s\ge15/7$, and at this point $e^{-\gamma}f(15/7)=(14/15)\log(8/7)>0.12$. Thus the colored pool contains at least
$$
(0.065\cdot0.12/0.21-o(1))X/\log M.
$$
With $h,q$ fixed, the source elements are determined by a pair $p,r$ with $pr\le X$. For each $p$ with positive demand, $X/p\ge M^{0.12}$, so its contribution is at most $\pi(X/p)\le(1+o(1))X/(0.12p\log M)$. The total demand for the label is at most $(\lambda_P/0.12+o(1))X/\log M$, less than the target capacity. The lower bound is at least as strong for the full pool $X=M/h$. Its demand is at most $(\lambda_Q\lambda_P/0.12+o(1))X/\log M$ by summing the same estimate over $q$ with quotient $X/q$, where $\lambda_Q=\sum_{q\in Q}1/q<0.0006$.

Within each profile choose the required number of distinct multiples for each label. Fill the union of these selections with other distinct positions in the profile until its size equals the number of source elements of the profile, using the proved capacity. Each position supplies a copy of the exact smooth part, and the number of occurrences selected covers each label's demand. A position selected for multiple labels uses distinct prime bases for those labels. Across the two colors this gives exactly $|A|$ primary positions covering the factors $kp$ of the smooth elements and $hq$ of all other elements.

### 3. Shared representatives for pairs $pr$

For each nonsmooth element choose independently a uniformly random third-color position divisible by its $pr$. A bad event is a coincidence between two choices whose pairs share a prime base. Coincidences between pairs with disjoint bases are allowed since the position supplies all the primes of both pairs. It suffices to avoid every bad event.

For fixed $p,r$ the number of elements with that pair is at most $\lambda_Q M/(pr)$ since for each allowed $q$ there are at most $\lfloor M/(pqr)\rfloor$ elements. Likewise, the number of nonsmooth elements with a given $p$ as a pair label is at most $\lambda_Q\lambda_R M/p$, and for a given $r$ it is at most $\lambda_Q\lambda_P M/r$, where $R$ denotes all primes in $(M^{0.12},M^{0.33})$. By Mertens, $\lambda_R<1.02$.

For identical pairs the coincidence probability is at most $pr/(0.075M)$. For distinct pairs sharing base $g=p$ or $g=r$, write $w,w'$ for their products. Their common pool consists of multiples of $\operatorname{lcm}(w,w')=ww'/g$. In both cases the least common multiple is less than $M^{1-\delta'}$ for fixed $\delta'>0$, since the upper exponents $0.331+2\cdot0.33$ and $0.33+2\cdot0.331$ are less than one. Hence there are at most $(1+o(1))Mg/(ww')$ shared positions, giving coincidence probability at most $(1+o(1))g/(0.075^2 M)$ after division by the sizes of both colored pools. In particular the sum of the probabilities of all bad events involving a fixed element is less than
$$
\frac{0.0006}{0.075}+\frac{0.0006(1.02+0.0031)}{0.075^2}+o(1)<\frac18.
$$

Apply the asymmetric Lovász local lemma. The neighbors of an event are the other events involving at least one of its two elements, since the choices for distinct elements are independent. For an event $E$ set $x_E=2\Pr(E)$. By the preceding bound for its two elements, the sum of $x_{E'}$ over its neighbors is less than $1/2$. Consequently the product $(1-x_{E'})$ is at least $1/2$ and $\Pr(E)\le x_E\prod_{E'\sim E}(1-x_{E'})$. Thus all bad events can be avoided. The union has at most one position per nonsmooth element and covers the product of all their pairs $pr$.

The primary and pair positions have disjoint colors. At most one unit of the exponent of $q$ per smooth element remains uncovered. For each prime the full interval has total valuation at least that of $[1,M]$, by counting multiples of all its powers. Each positive deficit can therefore be reduced by selecting a previously unused multiple of that prime. The number of additions is at most the number of smooth elements, for a total cost at most $2|A|$. □

File `NearCubicPairs.lean` checks the rational sieve and coloring margins, the upper exponents of the least common multiples, and the product bound in the local lemma. The analytic counting argument is given above.

### 4. A wider range for $q$ by fractional assignment of pairs

**Strengthening.** The same conclusion holds for
$$
 M^{0.33}<p\le M^{0.331},\qquad M^{0.34}\le q\le M^{0.3536}.
$$
Use four colors with probabilities $0.85,0.051,0.089,0.01$. The first two colors serve the same profiles and labels as in Sections 1–2. Retain at least the fractions $0.84$ and $0.046$ respectively. The value $0.046\cdot0.12/0.21$ still exceeds $0.0031/0.12$ strictly, so the marked pools of the second color meet their demands. By Mertens the mass is $\lambda_Q<0.04$, and $\log(0.3536/0.34)=\log(1.04)<0.04$, so the full pool also meets the demand from Section 2. The estimate for the smooth primary pools still applies.

For each label $e=pr$ let $m_e$ be its number of nonsmooth source elements. Call labels satisfying $m_e\ge(\log M)^2$ large. Use the third color for large labels and the fourth color for the rest. The least common multiple for distinct labels $e,f$ with a common base is still at most $M^{0.992}$. Each corresponding pool intersection has $\gg M^{0.008}$ positions before coloring. A Chernoff bound summed over polynomially many pairs gives a coloring with all three properties:
$$
 N_e:=\#\{b\text{ of the third color}:e\mid b\}\ge0.088 M/e,
\quad
 \#\{b\text{ of the third color}:\operatorname{lcm}(e,f)\mid b\}\le0.090M/\operatorname{lcm}(e,f),
$$
and at least $0.009 M/e$ positions of the fourth color in every required pool. These bounds include error $O(1)$ in the counts of multiples. The same coloring meets the requirements for the first two colors.

The direct argument of Section 3 works for the fourth color. For a given element there are only $O((\log M)^2)$ competitors with the same label, $O(M^{0.33}(\log M)^2)$ with the same $p$, and $O(M^{0.331}(\log M)^2)$ with the same $r$. The corresponding coincidence probabilities are $O(M^{0.661-1})$, $O(M^{0.331-1})$ and $O(M^{0.33-1})$ respectively. The sum of conflict probabilities per element tends to zero, so the local lemma selects all required pairs in the fourth color.

It remains to assign the large labels to third-color positions. At each position $b$ form the bipartite graph of large labels $e=pr$ dividing $b$, with vertices in the ranges $P$ and $R$. Put $a_e=32m_e/N_e$ and give each edge the fractional weight
$$
 x_e(b)=\frac{a_e}{1+S_e(b)},\qquad
 S_e(b)=\sum_{f:\ f\mid b,\ f\text{ large},\ f\cap e\ne\varnothing}a_f.
$$
Here intersection refers to the prime bases and $e$ occurs only once in the sum. At a vertex $v$ the sum of incident weights is at most $T_v/(1+T_v)\le1$, where $T_v$ is the sum of their $a_e$, since each corresponding denominator is at least $1+T_v$. Thus $x_e(b)$ belongs to the bipartite matching polytope. At each position independently choose a matching from a convex decomposition of the fractional vector. The probability of using label $e$ at position $b$ is $x_e(b)$, and the chosen labels there have disjoint bases.

Average $S_e(b)$ over the $N_e$ third-color multiples of fixed $e=pr$. The term $f=e$ is at most $32\lambda_Q/0.088$. For another $f$ sharing base $g$, the intersection proportion is at most $0.090 g/(0.088 f)$ by the coloring bounds, where $f$ in the denominator is a product of two primes. Combining with $a_f\le32m_f f/(0.088M)$ gives contribution at most $32\,(0.090/0.088^2)m_f g/M$. The sums $m_f$ over common $p$ and over common $r$ are respectively at most $\lambda_Q\lambda_R M/p$ and $\lambda_Q\lambda_P M/r$, as in Section 3. Thus
$$
 \frac1{N_e}\sum_{b:e\mid b} S_e(b)
 \le32\kappa,\qquad
 \kappa=\frac{0.04}{0.088}+\frac{0.04\cdot0.090}{0.088^2}(1.02+0.0031).
$$
By convexity of $1/(1+s)$ the expected number of uses of label $e$ in the independent matchings is at least $32m_e/(1+32\kappa)$. The Lean-verified inequality $\kappa+1/32<0.97$ provides margin $100/97$ relative to $m_e$. Edge-use indicators at different positions are independent, so the probability of fewer than $m_e$ uses is at most $\exp(-c(\log M)^2)$ with an absolute $c>0$. One outcome satisfies the requirements of all polynomially many labels. Delete any surplus uses of each label. Every position still carries compatible pairs.

The union of third- and fourth-color selections has at most one position per nonsmooth element. The first two colors require one further position for each source element. As in Section 3, the final repair for $q$ needs at most as many positions as there are smooth elements. This gives the exact bound $2|A|$. □
