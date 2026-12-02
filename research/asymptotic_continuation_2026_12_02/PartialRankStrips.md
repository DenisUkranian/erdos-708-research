# A certificate allowing several partially feasible ranks

Let $2\le r\le R$ be integers, and set $K=R-r+2$. Suppose every mask of rank at most $r$ is feasible and no mask of rank greater than $R$ is feasible. Feasibility among ranks $r+1,\ldots,R$ may be arbitrary. For any prices $w_i\in[0,1]$ and $d\in[0,1]$, there exists one multilinear polynomial of degree at most $r$, with zero constant coefficient, satisfying
$$
G(B)\le (W(B)-d)_+\quad\text{for all masks }B,
\qquad
G(B)\ge (W(B)-d-1)_+\quad\text{for all masks of rank at most }R,
$$
whenever either
$$
K(K-1)^2\le R(R-1)\qquad\text{or}\qquad 2K\le R.
$$
In particular one partially feasible rank is allowed at $R\ge4$, and two at $R\ge7$. The second inequality permits about half of the ranks at the top to have arbitrary feasibility.

## Second increments and paired interpolation

It suffices to prove $d=1$. For $d=0$ take $G=W$. For $0<d<1$ write $w_i=d v_i+u_i$, with $v_i=\min(w_i/d,1)$ and $u_i=(w_i-d)_+$. If $V,U$ are their respective sums, $(W-d)_+=U+d(V-1)_+$ and $(W-d-1)_+\le U+d(V-2)_+$. Apply the normalized certificate to $V$ and add $U$.

Put $f(B)=(W(B)-1)_+$. For $S$ of size $s\ge2$, let $c_2(S)$ be the average over distinct ordered $i,j\in S$ of
$$
f(S)-f(S\setminus\{i\})-f(S\setminus\{j\})+f(S\setminus\{i,j\}).
$$
Each increment is nonnegative by convexity of the hinge. For a mask $B$ of size $N$, let $F_s$ be the average of $f$ at its $s$-subsets and $C_s$ the average of $c_2$ at its $s$-subsets. Then $C_s=F_s-2F_{s-1}+F_{s-2}$, and $F_0=F_1=0$. Summing the differences gives
$$
f(B)=\sum_{s=2}^N (N-s+1) C_s
=\sum_{S\subseteq B,\,|S|\ge2} |S|c_2(S)\binom{N}{|S|-1}^{-1}.
$$

Write $\Delta=R-r$. For $2\le s\le r$ use the interpolant $\psi_s$ to $1/\binom{t}{s-1}$ on the longest even-length list of consecutive integer nodes ending at $R$ of length at most $r-s+1$. Its first node is $L=s+q$, where $q\in\{\Delta,\Delta+1\}$. Interpret an empty list as the zero polynomial. For $s>r$ also put $\psi_s=0$. The degree of each nonzero $\psi_s$ is at most $r-s$. For any integer $N\ge s$, the interpolation remainder is nonnegative because the divided difference of even order of the reciprocal is nonnegative and the consecutive nodes can be paired so each pair factor is nonnegative. The divided difference sign follows from the derivative sign of the product of positive reciprocal factors. This is the paired interpolation argument from [RankPermutationHinge.md](RankPermutationHinge.md).

Take
$$
G(B)=\sum_{S\subseteq B,\,2\le |S|\le r} |S|c_2(S)\psi_{|S|}(|B|).
$$
Here each summand is a multiple of $y_S$ times a polynomial in the label count, so multilinearization gives degree at most $r$. Nonnegative $c_2$ and the interpolation bound give $G(B)\le f(B)$ on all masks. For $N\le R$, every nonempty interpolant is also nonnegative at $N\ge s$. If $N$ is a node this is immediate, and if $N<L$ it follows from the positive expansion below. Thus $G$ is nonnegative on $N\le R$.

## The omitted-node loss is a sampling probability

Fix $2\le s\le N\le R$, and put $k=s-1$ and $j=N-s$. The relative loss $\rho_{s,N}$ is $1-\psi_s(N)/\binom{N}{k}^{-1}$. At an interpolation node this is zero. If $N<L$ and the list has degree $D=R-L\ge0$, use
$$
\binom{t}{k}^{-1}=k\int_0^1 u^{t-k}(1-u)^{k-1}\,du
$$
at the integer nodes, where the left side denotes the reciprocal binomial coefficient. The Newton formula for the interpolant, integrated term by term, replaces $u^{N-L}$ by the sum of its first $D+1$ positive terms in powers of $1-u$ around $u=1$. Explicitly, with $h=L-N>0$, this sum is $\sum_{a=0}^{D}\binom{h+a-1}{a}(1-u)^a$. To see this, the $a$-th forward difference of $u^{t-L}$ at $L$ is $(u-1)^a$, and $\binom{N-L}{a}=(-1)^a\binom{h+a-1}{a}$.

After division by the reciprocal binomial coefficient at $N$, the integration density is $\operatorname{Beta}(j+2,N-j-1)$. For fixed $u$, the omitted fraction is the probability that $R-N=D+h$ independent Bernoulli trials of success probability $u$ contain fewer than $h$ successes. This follows by interpreting the retained sum times $u^h$ as the probability that the $h$-th success occurs by trial $D+h$.

Realize the beta variable as the $(j+2)$-nd order statistic of $N$ original uniform marks, and take $R-N$ additional independent uniform marks. The comparison of these marks gives
$$
\rho_{s,N}=\Pr\bigl(\text{at least }j+2\text{ original marks among the first }q+1\bigr).
$$
Indeed the $(j+2)$-nd original mark has combined position $j+2$ plus the number of additional marks preceding it, and $j+h+1=q+1$. For $s=r$ the empty node list corresponds to $q=\Delta+1$ and the same event is certain because there are only $R-N$ additional marks. For $s>r$, even the first $\Delta+1$ positions must contain at least $j+2$ original marks, so the loss equals one. In every case
$$
\rho_{s,N}\le \Pr(H\ge j+2),
$$
where $H$ is the count of original marks in a uniform sample of $K=\Delta+2$ out of $R$ labels. This is a hypergeometric random variable.

Define $S_m=\sum_{j=0}^{m-1}(j+1)C_{N-j}$ for $0\le m\le N-1$. The loss $f(B)-G(B)$ is at most $\mathbb E S_{\max(H-1,0)}$ by nonnegativity of every $C_s$.

## Bounds for the lost increments

We only need to bound the loss when $W=W(B)>2$, since $G$ is nonnegative on ranks up to $R$. In that case $N\ge3$. Put $c=W-1$ and let $T_a$ be the average of $(W(D)-c)_+$ at the uniformly chosen $a$-subsets $D$ of $B$. A complementary subset gives $F_{N-a}=W-1-aW/N+T_a$. As $T_0=T_1=0$, telescoping the second differences gives
$$
S_m=mT_{m+1}-(m+1)T_m.
$$
The function $T_a$ is convex and coordinatewise decreasing in the original prices when written as the average of $(1-W(B\setminus D))_+$. To maximize it under $W\ge2$, first decrease prices to total exactly two. A convex function on the resulting hypersimplex takes its maximum at some vertex. This follows by moving mass between two fractional coordinates to reach an endpoint with at least as large a value, until all prices are integral. The vertices therefore have two unit prices and all other prices zero. For these prices $T_a$ equals the probability that both unit prices are selected, giving $T_a\le a(a-1)/[N(N-1)]$.

It follows that $S_{\max(H-1,0)}\le H(H-1)^2/[N(N-1)]$. Writing $(u)_b=u(u-1)\cdots(u-b+1)$, the hypergeometric factorial moment is $\mathbb E(H)_b=(K)_b(N)_b/(R)_b$. This follows by summing the indicators that each of the ordered $b$-tuples of original labels is selected. As $H(H-1)^2=(H)_2+(H)_3$, the expected loss is at most
$$
\frac{(K)_2}{(R)_2}+\frac{(K)_3(N-2)}{(R)_3}
\le\frac{K(K-1)^2}{R(R-1)}.
$$
This proves the first sufficient condition.

For the second condition, sample $K$ from the $R$ labels with the additional labels given zero price, and let $X$ be the sum of the selected prices. Conditional on $H=m+1\ge2$, the original labels form a uniform $(m+1)$-subset $D$ of $B$. Writing $h=(X-c)_+$, the integrand for $S_m$ is
$$
mh-\sum_{i\in D}(h-w_i)_+=\sum_{i\in D}\min(h,w_i)-h\le c\,\mathbf1_{X>c}.
$$
For $H=0,1$ the loss is zero. We bound the expected loss assuming $p=K/R\le1/2$. Use uniform sampling from the $R$ labels, with the $R-N$ additional labels priced zero. Let $Y=W-X$ be the omitted load.

**When $2<W\le3$.** Sample two disjoint uniform sets of $K$ labels by taking consecutive blocks in a random order. They cannot both have load greater than $c=W-1\ge W/2$. Each has the law of the original sample, so $\Pr(X>c)\le1/2$. The expected loss is therefore at most $c/2\le1$ by the integrand bound above.

**When $3<W\le4$.** Dropping $-h$ in the integrand gives an expected loss at most
$$
p\sum_i \mathbb E[\min(w_i,(1-Y)_+)\mid i\text{ selected}].
$$
Conditional on selection of $i$, the selected other labels form a uniform $(K-1)$-subset of the other $R-1$ labels. Couple two such subsets to be disjoint. Their complements together cover the other labels, so their omitted loads sum to at least $W-w_i\ge2$. At most one omitted load can be below one. Consequently the conditional expectation is at most $w_i/2$, which gives loss at most $pW/2\le1$.

**When $4<W\le5$.** For $0\le w\le1$ and $Y\ge0$,
$$
\min(w,(1-Y)_+)\le \frac{w}{1+w}(2-Y)_+.
$$
For $Y\le1-w$ the bound follows from $2-Y\ge1+w$. For $1-w<Y<1$ it follows from a linear comparison with equality at $Y=1-w$. For $Y\ge1$ the left side vanishes.

Fix a selected label of price $w$. Given selection of this label, the $R-K$ omitted labels are a uniform subset of the other $R-1$ labels. Let $A_j$ be the average of $(2-s)_+$ with $s$ the sum of a uniform $j$-subset of the other labels. The sequence $A_j$ is decreasing and discretely convex. Monotonicity follows by adjoining a random label. Nonnegative second differences follow by adjoining two at once, since the mixed second difference of a convex function of an additive load is nonnegative. Hence its piecewise-linear interpolation on $[0,R-1]$ is convex and decreasing. By Jensen's inequality its value at $R-K\ge(R-1)/2$ is at most $\mathbb E A_Z$, where $Z\sim\operatorname{Binomial}(R-1,1/2)$. The latter expectation is exactly the mean of $(2-s)_+$ for independent fair choices of the other labels.

This independent mean is convex and coordinatewise decreasing in the other prices. Their total is at least $4-w$. Decrease prices to sum exactly $4-w$, then maximize at a vertex of that slice of the unit cube by moving mass between fractional coordinates. Such a vertex has three unit prices and one price $1-w$, with all additional prices zero. With fair choices, conditioning on whether the price $1-w$ is selected gives
$$
\mathbb E A_Z\le \frac12\frac{5}{8}+\frac12\frac{1+4w}{8}
=\frac{3+2w}{8}\le\frac{3(1+w)}8.
$$
The displayed expression follows by counting zero or one of the three unit prices selected. The conditional expectation of $\min(w,(1-Y)_+)$ is therefore at most $3w/8$. Summing shows loss at most $3pW/8\le15/16$.

**When $W>5$.** Dropping $-h$ in the integrand and integrating the minimum over its height bounds the expected loss by
$$
\sum_i \Pr(i\text{ selected})\int_0^{w_i}
                 \Pr(X>c+z\mid i\text{ selected})\,dz .
$$
Conditional on selection of $i$, any particular $a$ other labels are selected with probability $(K-1)_a/(R-1)_a\le(1/2)^a$. Set $b=4$, $\lambda=\log b$, and $y=\log(1+(b-1)/2)=\log(5/2)$. Expand $b^{X-w_i}$ as a product of factors $1+(b^{w_j}-1)\mathbf1_{j\text{ selected}}$ over $j\ne i$. Its conditional mean is at most $\prod_{j\ne i}(1+(b^{w_j}-1)/2)\le\exp(y(W-w_i))$. The second inequality uses convexity of $w\mapsto\log((1+b^w)/2)$ and its endpoint values zero and $y$. Exponential Markov and integration give
$$
\mathbb E S_{\max(H-1,0)}\le \frac{1}{2\lambda}e^{yW-\lambda c}
        \sum_i (e^{\lambda w_i}-1)e^{-y w_i} .
$$
For $0<w\le1$, the expression $(e^{\lambda w}-1)e^{-yw}/w$ is $\int_{-y}^{\lambda-y}e^{uw}\,du$. It extends continuously to $w=0$ and is convex in $w$, so is at most the larger of its endpoint values $\lambda$ and $(b-1)e^{-y}=6/5$. The latter is at most $\log4$ by the first term of the logarithm series $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ at $z=3/5$. Thus the loss is at most
$$
\tfrac12 bW\exp(-(\lambda-y)W)=2W(5/8)^W\le 10(5/8)^5<1.
$$
The middle inequality holds because $W(5/8)^W$ decreases for $W\ge5$, using $\log(8/5)\ge6/13>1/5$ from the same first logarithm term. The four cases prove the second sufficient condition.

The degree condition is within two ranks of a necessary one. If $R>2r$, use $R$ labels of price $1/r$ and cost $1/R$. The two bounds force $G=0$ on all masks of rank at most $r$, so the Boolean Möbius formula forces every coefficient of degree at most $r$ to vanish. But the full mask is feasible with load $R/r>2$, and the source bound prohibits the zero polynomial.

[PartialRankStrips.lean](PartialRankStrips.lean) checks the factorial-moment algebra, the scalar conditional estimate, and the rational tail constants. The independent [exact replay](check_partial_rank_strips.py) compares the beta-integrated interpolation loss and sampling probabilities on 98,890 tuples with $2\le R\le30$.

## Arithmetic application

Fix integers $R,r$ in the theorem. Let all nonzero external prices lie on the prime strip
$$
M^{1/(R+1)}<p\le M^{1/r}.
$$
With costs $x_p=\log p/\log M$, every external mask of size at most $r$ is feasible, and no feasible mask has size above $R$. Hence the theorem gives the two-to-one hinge comparison uniformly in an interval shift, with an arbitrary subpower core and all other prices zero. The transfer is the one in [MomentRoute.md](MomentRoute.md), as applied to a fixed rank and a subpower core in [MixedRankSix.md](MixedRankSix.md).

If the core prices also vanish, the direct modulus count from [CubicHeavyThirdLight.md](CubicHeavyThirdLight.md) gives an error of $O_R(M/\log M)$. In that count replace the bound eight on degree by $r$ and the smallest prime cutoff by $M^{1/(R+1)}$. The excess valuation contribution at the canonical source is $O_R(M^{1-1/(R+1)})$. Thus for this strip and zero core the dual objective is bounded by $2n+O_R(M/\log M)$.

These strips can contain many consecutive cardinality ranges. For example $R=60,r=32$ satisfies $(R-r+2)/R=1/2$, and treats arbitrary prices on $M^{1/61}<p\le M^{1/32}$. The unrestricted comparison still requires a common polynomial across arbitrary exponent bands.
