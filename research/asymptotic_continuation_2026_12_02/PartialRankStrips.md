# A certificate allowing several partially feasible ranks

Let $2\le r\le R$ be integers, and set $K=R-r+2$. Suppose every mask of rank at most $r$ is feasible and no mask of rank greater than $R$ is feasible. Feasibility among ranks $r+1,\ldots,R$ may be arbitrary. For any prices $w_i\in[0,1]$ and $d\in[0,1]$, there exists one multilinear polynomial of degree at most $r$, with zero constant coefficient, satisfying
$$
G(B)\le (W(B)-d)_+\quad\text{for all masks }B,
\qquad
G(B)\ge (W(B)-d-1)_+\quad\text{for all masks of rank at most }R,
$$
if and only if $R\le 2(r-1)$ for the uniform statement over all such families. Equivalently, the minimum uniform degree is $\lceil R/2\rceil+1$. In particular one partially feasible rank is allowed at $R\ge4$ and two at $R\ge6$.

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

## Exact bound for the lost increments

Only $W=W(B)>2$ requires a loss bound, since the polynomial is nonnegative on masks of rank at most $R$. Put $c=W-1$ and let $T_a$ be the mean of $(W(D)-c)_+$ on uniform $a$-subsets $D$ of $B$. The complementary load gives $F_{N-a}=W-1-aW/N+T_a$. Since $T_0=T_1=0$, telescoping the second differences yields
$$
S_m=mT_{m+1}-(m+1)T_m .
$$

Pad the $N$ labels by $R-N$ zero prices and sample a uniform $K$-set. Let $D$ be its original labels, $Y=W-W(D)$ and $z=(1-Y)_+$. Conditional on $|D|=m+1$, the average of
$$
Q(D)=sum_{iin D}min(w_i,z)-z
$$
is $S_m$. To see this, replace each $min(w_i,z)$ by $z-(z-w_i)_+$ and average the deleted subsets $D\setminus\{i\}$, whose size is $m$. When $|D|=0$ or $1$, $Q(D)=0$. Thus the total interpolation loss is at most $\mathbb E Q(D)$.

Set $L=R-K$. Let $J_j$ denote the mean of $(W(E)-1)_+$ over a uniform $j$-subset $E$ of the padded population, and put $\Delta=J_{L+1}-J_L$. Adjoining an omitted label gives a uniform $(L+1)$-subset, so
$$
\mathbb E\sum_{i\in D}\min(w_i,z)=KW/R-K\Delta,qquad
\mathbb Ez=1-LW/R+J_L.
$$
For the first equality use $\min(w_i,z)=w_i-[(Y+w_i-1)_+-(Y-1)_+]$. The second equality follows by writing the positive part as $z=1-Y+(Y-1)_+$. The loss is therefore at most $W-1-J_L-K\Delta$.

The sequence $J_j$ is discretely convex by the average of the nonnegative mixed second differences of the hinge over two adjoined labels. As $J_0=0$, this gives $\Delta\ge J_{L+1}/(L+1)$. Jensen's inequality gives $J_{L+1}\ge(L+1)W/R-1$. Consequently
$$
J_L+K\Delta
=J_{L+1}+(K-1)\Delta
\ge \frac{R}{L+1}J_{L+1}
\ge W-\frac{R}{L+1}.
$$
The condition $R\le2(r-1)$ is exactly $2K\le R+2$, or $R/(L+1)\le2$. Thus the loss is at most one, proving the source bound.

## Necessity of the degree

If $R>2(r-1)$, use $m$ labels of equal cost $1/R$ and equal price $1/(r-1)$, where $m$ can be arbitrarily large. Both hinges vanish on subsets of size at most $r-1$. Consequently every coefficient below degree $r$ vanishes by Boolean inversion. Average over permutations of the $m$ labels. The resulting degree-$r$ polynomial is $a\binom{|B|}{r}$, and the lower hinge at rank $R$ forces $a\ge (R/(r-1)-2)/\binom{R}{r}>0$. The upper hinge on the full mask grows only linearly in $m$, whereas $a\binom{m}{r}$ grows like $m^r$. Thus a uniform degree-$r$ certificate requires $R\le2(r-1)$. For $R=7,r=4,m=11$ the contradiction is already finite and checked in [RankSevenDegreeFour.lean](RankSevenDegreeFour.lean).

[PartialRankStrips.lean](PartialRankStrips.lean) checks the sampled hinge identities and the scalar optimal-degree estimate. The independent [exact replay](check_partial_rank_strips.py) compares the beta-integrated interpolation loss and sampling probabilities on 98,890 tuples with $2\le R\le30$.

## Arithmetic application

Fix integers $R,r$ in the theorem. Let all nonzero external prices lie on the prime strip
$$
M^{1/(R+1)}<p\le M^{1/r}.
$$
With costs $x_p=\log p/\log M$, every external mask of size at most $r$ is feasible, and no feasible mask has size above $R$. Hence the theorem gives the two-to-one hinge comparison uniformly in an interval shift, with an arbitrary subpower core and all other prices zero. The transfer is the one in [MomentRoute.md](MomentRoute.md), as applied to a fixed rank and a subpower core in [MixedRankSix.md](MixedRankSix.md).

If the core prices also vanish, the direct modulus count from [CubicHeavyThirdLight.md](CubicHeavyThirdLight.md) gives an error of $O_R(M/\log M)$. In that count replace the bound eight on degree by $r$ and the smallest prime cutoff by $M^{1/(R+1)}$. The excess valuation contribution at the canonical source is $O_R(M^{1-1/(R+1)})$. Thus for this strip and zero core the dual objective is bounded by $2n+O_R(M/\log M)$.

These strips can contain many consecutive cardinality ranges. For example $R=60,r=31$ satisfies $R=2(r-1)$, and treats arbitrary prices on $M^{1/61}<p\le M^{1/31}$. The unrestricted comparison still requires a common polynomial across arbitrary exponent bands.
