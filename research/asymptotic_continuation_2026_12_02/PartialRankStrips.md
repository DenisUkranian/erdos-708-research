# A certificate allowing several partially feasible ranks

Let $2\le r\le R$ be integers, and set $K=R-r+2$. Suppose every mask of rank at most $r$ is feasible and no mask of rank greater than $R$ is feasible. Feasibility among ranks $r+1,\ldots,R$ may be arbitrary. For any prices $w_i\in[0,1]$ and $d\in[0,1]$, there exists one multilinear polynomial of degree at most $r$, with zero constant coefficient, satisfying
$$
G(B)\le (W(B)-d)_+\quad\text{for all masks }B,
\qquad
G(B)\ge (W(B)-d-1)_+\quad\text{for all masks of rank at most }R,
$$
whenever either
$$
K(K-1)^2\le R(R-1)\qquad\text{or}\qquad 4K\le R.
$$
In particular one partially feasible rank is allowed at $R\ge4$, and two at $R\ge7$. The second inequality permits about a quarter of the ranks at the top to have arbitrary feasibility.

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
The inequality uses $\sum_{i\in D}\min(h,w_i)\le X$ when $h>0$, and the integrand is zero when $h=0$. The losses for $H=0,1$ are zero. Thus the expected loss is at most $c\Pr(X>c)$.

Write $p=K/R$ and let $b=5/2$. Any particular $a$ labels are selected with probability $(K)_a/(R)_a\le p^a$. Expanding $b^X$ as a product of factors $1+(b^{w_i}-1)\mathbf1_{i\text{ selected}}$, with nonnegative coefficients, gives
$$
\mathbb E b^X\le\prod_i(1+p(b^{w_i}-1))\le \exp((3/2)pW).
$$
The last inequality uses $b^{w_i}-1\le (b-1)w_i$ by convexity on $[0,1]$. For $p\le1/4$, Markov's inequality and $\log(5/2)\ge183/200$ give
$$
c\Pr(X>c)\le e^{3/8}c\exp(-27c/50)\le\frac{50}{27}e^{-5/8}<1.
$$
The logarithm bound follows from the first three terms of $2\sum_{j\ge0}(3/7)^{2j+1}/(2j+1)$. The middle bound uses the maximum of $c\exp(-27c/50)$, and the last follows from the first four terms of the exponential series at $5/8$. In both cases the certificate loses at most one from $f(B)$ and is nonnegative, which proves the source bound.

[PartialRankStrips.lean](PartialRankStrips.lean) verifies the scalar deletion identity, the factorial-moment algebra, and the rational bounds for the logarithm and exponential series. The interpolation and sampling arguments are given above.

## Arithmetic application

Fix integers $R,r$ in the theorem. Let all nonzero external prices lie on the prime strip
$$
M^{1/(R+1)}<p\le M^{1/r}.
$$
With costs $x_p=\log p/\log M$, every external mask of size at most $r$ is feasible, and no feasible mask has size above $R$. Hence the theorem gives the two-to-one hinge comparison uniformly in an interval shift, with an arbitrary subpower core and all other prices zero. The transfer is the one in [MomentRoute.md](MomentRoute.md), as applied to a fixed rank and a subpower core in [MixedRankSix.md](MixedRankSix.md).

If the core prices also vanish, the direct modulus count from [CubicHeavyThirdLight.md](CubicHeavyThirdLight.md) gives an error of $O_R(M/\log M)$. In that count replace the bound eight on degree by $r$ and the smallest prime cutoff by $M^{1/(R+1)}$. The excess valuation contribution at the canonical source is $O_R(M^{1-1/(R+1)})$. Thus for this strip and zero core the dual objective is bounded by $2n+O_R(M/\log M)$.

These strips can contain many consecutive cardinality ranges. For example $R=40,r=32$ satisfies $(R-r+2)/R=1/4$, and treats arbitrary prices on $M^{1/41}<p\le M^{1/32}$. The unrestricted comparison still requires a common polynomial across arbitrary exponent bands.
