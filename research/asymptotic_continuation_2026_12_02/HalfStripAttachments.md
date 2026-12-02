# Two attachments to a partially feasible rank strip

Let \(P=C\sqcup H\), and let the feasible masks form a downward-closed family. Suppose every feasible mask has at most two labels from \(H\). Singletons in \(H\) that are infeasible can be removed. For \(j=0\), suppose every \(C\)-mask of rank at most \(r_0\) is feasible and no feasible \(C\)-mask has rank greater than \(R_0\), where \(2\le r_0\le R_0\). For each \(h\in H\), suppose every \(C\)-mask of rank at most \(r_h\) is feasible with \(h\), and no \(C\)-mask of rank greater than \(R_h\) is feasible with \(h\), where \(1\le r_h\le R_h\). Admissibility above these lower ranks may be arbitrary, as may be the links of pairs from \(H\).

Put
\[
 K_0=R_0-r_0+2,\qquad K_h=R_h-r_h+1.
\]
Assume the base and attachment parameters satisfy
\[
 2K_0\le R_0+2,\qquad 2K_h\le R_h\quad(h\in H).
 \tag{1}
\]
Then for arbitrary prices \(w_i\in[0,1]\) and \(d\in[0,1]\) there is a single polynomial \(G\), supported on nonempty feasible monomials, such that \(G(B)\le (W(B)-d)_+\) for all masks and \(G(B)\ge (W(B)-d-1)_+\) for every feasible mask.

## The common polynomial

It suffices to take \(d=1\). For \(d=0\) use \(G=W\). For \(0<d<1\), put \(z_i=\min(w_i/d,1)\) and \(v_i=(w_i-d)_+\), with sums \(Z,V\). Then \((W-d)_+=V+d(Z-1)_+\) and \((W-d-1)_+\le V+d(Z-2)_+\). Apply the result at threshold one to \(z_i\), multiply by \(d\), and add the linear term \(V\).

Write \(f(u)=(u-1)_+\), and put \(f_h(u)=f(u+w_h)-f(u)\). The functions \(f_h\) are nonnegative, nondecreasing, and one-Lipschitz, with \(f_h(0)=0\). On \(C\) take \(G_0\) from the [second-increment interpolation](PartialRankStrips.md) with parameters \(r_0,R_0\) applied to \(f(W_C)\). For each \(h\), take the first-increment polynomial \(G_h\) below with parameters \(r_h,R_h\) applied to \(f_h(W_C)\). The polynomial in the theorem is
\[
 G(B)=G_0(B\cap C)+\sum_{h\in B\cap H}G_h(B\cap C).
\]
The term for \(h\) includes its indicator when written as a polynomial. Every monomial is feasible by the degree cap of its interpolant and the lower ranks in the hypotheses. The bound on arbitrary target masks follows from the separate upper bounds and
\[
 f(u)+\sum_{h\in V}f_h(u)\le f\Bigl(u+\sum_{h\in V}w_h\Bigr).
\]
Indeed the hinge's marginal increment is nondecreasing in its base, so each summand can be evaluated at the base plus all preceding exceptional prices. Each interpolant is nonnegative at the source ranks through its respective \(R_j\), so \(G\ge0\) on feasible masks.

## First-increment interpolation and omitted labels

For a nonnegative inclusion-monotone \(F\) with \(F(\varnothing)=0\), set
\[
 c(S)=\frac1{|S|}\sum_{i\in S}[F(S)-F(S\setminus\{i\})].
\]
For a mask \(A\) of rank \(N\), averaging a random permutation gives \(F(A)=\sum_{\varnothing\ne S\subseteq A}c(S)/\binom N{|S|}\). Replace \(1/\binom{t}{s}\) by its interpolant on the longest even-length set of consecutive nodes ending at \(R\) with length at most \(r-s+1\), where \(s=|S|\). Empty lists and \(s>r\) give zero. Each term after multiplication by \(y_S\) has degree at most \(r\). This interpolant is a minorant at every integer \(N\ge s\), by the completely monotone reciprocal kernel and pairing of consecutive nodes, as in [RankPermutationHinge.md](RankPermutationHinge.md). Its value is nonnegative for \(s\le N\le R\). At a node this holds by equality, and before the first node it follows from the positive Newton expansion used next.

To bound its loss for \(s\le N\le R\), let \(q\) be the first node minus \(s\). For a nonempty node list \(q\) is \(R-r\) or \(R-r+1\). If \(N\) is earlier than the first node, write \(j=N-s\) and \(a=q-j>0\). In the beta integral
\[
 \binom Ns^{-1}=s\int_0^1 u^{N-s}(1-u)^{s-1}\,du
\]
the positive Newton expansion used for this interpolant keeps the first \(R-(s+q)+1\) terms in the expansion of \(u^{-a}\) in powers of \(1-u\). By the negative-binomial identity, its omitted fraction at fixed \(u\) is the probability that fewer than \(a\) of \(R-N\) Bernoulli trials succeed with probability \(u\). After normalization, \(u\) is \(\mathrm{Beta}(j+1,s)\), the \((j+1)\)-st original order statistic among \(N\) uniform marks. Adding \(R-N\) independent uniform marks realizes the omitted fraction as the probability that the \((j+1)\)-st original appears within the first \(q\) of all \(R\) marks. For a retained node the omitted fraction is zero. For \(s\ge r\) the zero interpolant's loss is dominated by the same event with \(q=R-r+1\), which is certain because there are only \(R-N\) added marks.

Thus, with \(K=R-r+1\), the loss after summing the terms for all \(S\subseteq A\) is at most
\[
 \mathbb E[F(A)-F(A\setminus D)],
 \tag{2}
\]
where \(D\) is the original part of a uniform \(K\)-subset of \(R\) labels, padded by \(R-N\) dummy labels. For fixed original omitted size \(m\) the payoff equals the sum of the last \(m\) averaged first increments. It is nondecreasing in \(m\).

For the second-increment interpolant the [published omitted-node identity](PartialRankStrips.md) gives the same sampling bound with \(K_0=R_0-r_0+2\). With \(D\) now of original size \(m\), its payoff is the sum of the last \((m-1)_+\) averaged second increments, weighted in reverse order by \(1,2,\ldots,(m-1)_+\), which is nondecreasing in \(m\). When the full cheap load \(W\ge1\), write \(Y=W(A\setminus D)\), \(z=(1-Y)_+\). Conditional on \(m\), this payoff equals the expectation of
\[
 Q(D)=\sum_{i\in D}\min(w_i,z)-z.\tag{3}
\]
For the telescoping identity, put \(T_a=\mathbb E[(W(D_a)-(W-1))_+]\) for a uniform \(a\)-subset \(D_a\) of \(A\). Its \(T_0\) is zero. The reversed second increments are \(T_j-2T_{j+1}+T_{j+2}\), so the weighted sum for \(m\ge2\) is \((m-1)T_m-mT_{m-1}\). Average deletions of one element from \(D\) and use \(z-(z-w_i)_+=\min(z,w_i)\) to obtain (3). For \(m=0,1\), the same integrand is zero because \(W\ge1\).

## A common population for the loss bounds

Fix a feasible source with cheap labels \(A\) of rank \(N\) and exceptional labels \(U\). We may assume \(R_h\le R_0\), by replacing \(r_h,R_h\) by their minima with \(R_0\). This preserves the rank hypotheses. It also preserves \(R_h\le2r_h-2\), which is the condition (1) on an attachment, because either only \(R_h\) decreases or both become \(R_0\ge2\).

Let \(R=2\lceil R_0/2\rceil=2m\). Use a population consisting of the \(N\) original labels and \(R-N\) zero-price labels. The base interpolant's omission loss is at most (3) for an omitted sample of size \(m+1\) from this population. Its loss bound is nondecreasing in the omitted original count. If \(R_0=2m\), enlarge to \(m+1\) in the same population, since \(K_0\le m+1\). If \(R_0=2m-1\), then \(K_0\le m\); after padding with one zero, the \((m+1)\)-sample has old part of size \(m\) or \(m+1\). Couple the sample sizes with prefixes of one uniform order of the old population.

Suppose \(W=W(A)\ge1\). The combined unsampled sum \(f(W)+\sum_{h\in U}f_h(W)\) equals the full target hinge. For an attachment's own sample with retained cheap load \(Y_h\), the loss in (2) is \(f_h(W)-f_h(Y_h)=\min(w_h,(1-Y_h)_+)\). Bound this by \((1-Y_h)_+\), which is convex and nondecreasing in the omitted load. Its expected value is at most \(\mathbb E(1-Y)_+\) for a half sample of \(m\) omitted labels from the population of size \(R\). To prove this, first enlarge the attachment sample to \(\lfloor R_h/2\rfloor\). If \(R_h\) is odd, add one zero and take the half sample from its padded population, as before. From any even population of size \(2m\), add two zero-priced labels and take a half sample of size \(m+1\). Conditional on the number of new zeros selected, the old part is uniform of size \(m+1,m,m-1\), respectively. The first and last cases have the same probability by complement symmetry. For any convex function of the omitted load, its mean over a uniform \(a\)-subset is discretely convex in \(a\): adjoining two distinct labels in random order gives the second difference as the mean of their nonnegative mixed increments. Thus the two-zero padding cannot decrease the mean. Repeat until the population has size \(R\).

For a uniform \(a\)-subset of the padded population let \(F_a\) be the average of \(f\) of its load. The sequence \(F_a\) is discretely convex by the nonnegative mixed second differences of the hinge. In a sample with \(L\) retained labels and \(K=R-L\) omitted labels,
\[
 \mathbb E\sum_{i\in D}\min(w_i,z)=KW/R-K(F_{L+1}-F_L),
 \qquad
 \mathbb Ez=1-LW/R+F_L.
\]
The first identity follows from \(\min(w,z)=w-[f(Y+w)-f(Y)]\), since a uniformly chosen omitted label extends the retained set to a uniform \((L+1)\)-subset. Thus the mean of the base integrand (3) for \(K=m+1\), \(L=m-1\) is
\[
 W-1-F_{m-1}-(m+1)(F_m-F_{m-1})
 =W-1-F_m-m(F_m-F_{m-1}).
\]
Each attachment loss is at most the mean gap for the half sample \(K=L=m\), which is \(1-W/2+F_m\). There are at most two. The joint loss is therefore at most
\[
 1+F_m-m(F_m-F_{m-1})\le1
\]
by discrete convexity and \(F_0=0\). The full source hinge is paid.

If \(W<1\), nonnegativity suffices unless exactly two exceptional labels with prices \(t,s\) have \(W+t+s>2\). In that case \(W+t>1\) and \(W+s>1\), and the full sum of both marginals minus \(W+t+s-2\) is exactly \(W\). The base hinge is zero. Each marginal's loss is at most the omitted cheap load by the Lipschitz bound. Each attachment uses its own sampling law in (2) and has mean omitted cheap load \(K_h W/R_h\le W/2\). Thus their joint loss is at most \(W\). This proves the theorem.

With no attachments, this calculation includes the half-strip regime in [PartialRankStrips.md](PartialRankStrips.md). The Lean file checks the scalar hinge identities, the joint loss bound, and the below-threshold reserve. The interpolation, sampling and averaged inequalities are given above. The independent [exact replay](check_half_strip_attachments.py) checks 6,019 first-increment omission identities and 4,319 joint loss bounds.

## Arithmetic transfer

Choose \(0<a<b\), \(0<\delta<2/3\), and suppose
\[
 b/a+4b/\delta\le2.
\]
Nonzero external prices may lie anywhere in the union of the cheap strip \(M^a<p\le M^b\) and the exceptional band \(M^{1/3}<p\le M^{1-\delta}\). With logarithmic costs, use \(r_0=\lfloor1/b\rfloor\), \(R_0=\lfloor1/a\rfloor\), \(r_h=\lfloor(1-x_h)/b\rfloor\), and \(R_h=\lfloor(1-x_h)/a\rfloor\). At most two labels of the exceptional band can coexist. This inequality gives \(R_0\le2r_0-2\), using \(\delta<1\), and \(R_h\le2r_h-2\) since \(1-x_h\ge\delta\). These are precisely (1). The inequality also ensures the required lower bounds on \(r_0,r_h\), since \(b/a>1\).

For fixed band exponents the certificate then gives the two-hinge comparison with error \(o(M)\), uniformly over shifts, by the compatible moment transfer in [MomentRoute.md](MomentRoute.md), including arbitrary prices in a subpower core. With no core, the direct modulus count gives \(O_{a,b,\delta}(M/\log M)\) error. For instance \(a=1/100\), \(b=1/60\), and \(\delta=1/4\) satisfy the condition. For fixed \(\delta\), the admissible ratio \(b/a\) approaches two as \(b\) tends to zero.
