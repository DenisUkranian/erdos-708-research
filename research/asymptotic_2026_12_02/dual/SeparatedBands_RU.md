# Arbitrary prices on separated prime bands

**Theorem.** Let \(y=M^{o(1)}\), give every prime \(p\le M\) a price \(w_p\in[0,1]\), and split the positive exterior support \(p>y\) into \(S\) and \(Q\). Assume
\[
\begin{gathered}
 w_p\in[1/2,1]\quad(p\in S),\
 q q'> M\quad(q,q'\in Q,\ q\ne q'),\
 p^{15}q\le M\quad(p\in S,\ q\in Q,\ pq\le M).
\end{gathered}
\tag{1}
\]
Prices on \(Q\) and on the small core \(p\le y\) are arbitrary. Then for \(X(v)=\sum_p w_p v_p(v)\), any interval \(I\) of \(M\) consecutive positive integers, and \(t_0\in[0,1]\), uniformly,
\[
 \sum_{v=1}^M(t_0+X(v)-2)_+\le\sum_{v\in I}(t_0+X(v)-1)_++o(M).
\tag{2}
\]
For example, for every fixed \(0<\alpha<1/30\) it suffices that \(S\subseteq(y,M^\alpha]\) and \(Q\subseteq(\sqrt M,M^{1-15\alpha}]\). Condition \(p^{15}q\le M\) concerns only compatible pairs, so \(Q\) may also include primes incompatible with every \(p\in S\).

## Decomposition at a large prime

If \(\sum_p w_p/p\ge1263/1000\), the canonical cap at two has mean at least one by the [large-mass theorem](MassThreshold_RU.md), covering the target cap. The linear sum of valuations is at least as large on the target by counting multiples of prime powers. Henceforth \(\sum_{p\in S}1/p<L=127/50\).

We may increase \(y\) to \(\max(y,\log M)\). Initially count only first occurrences of exterior primes. This costs at most \(M\sum_{p>y}1/[p(p-1)]=o(M)\) in total on the source, and discarding repeats on the target only decreases its penalty. Put \(B(v)=t_0+\sum_{p\le y}w_pv_p(v)+\sum_{p\in S} w_p\mathbf1_{p\mid v}\). For \(x\in\mathbf R\) and \(\ell\ge0\) and threshold \(t\) write
\[
 D_t(x,\ell)=(x+\ell-t)_+-(x-t)_+
\]
for the hinge increment. It lies between zero and \(\ell\) and is nondecreasing in \(x\). Thus \(D_t(x,\ell_1+\ell_2)\ge D_t(x,\ell_1)+D_t(x,\ell_2)\) for \(\ell_1,\ell_2\ge0\) by decomposing the left side into increments at \(x\) and \(x+\ell_1\).

On the source, \(qq'>M\) permits at most one label \(q\in Q\). Thus the full threshold-two hinge equals \((B-2)_+\) plus the sum of individual increments \(\mathbf1_{q\mid v}D_2(B,w_q)\). On the target, superadditivity bounds the threshold-one hinge below by the base hinge plus the sum of individual increments. The base comparison for load \(B\) follows from [transfer with a growing core](SubpowerCore_RU.md) because prices on \(S\) are at least \(1/2\).

Fix \(q\in Q\), divide its multiples by \(q\), and put \(H=M/q\), \(\ell=w_q\) and \(S_q=\{p\in S:p\le H\}\). No exterior prime from \(S\setminus S_q\) occurs in the source quotient. Removing these primes on the target gives a lower bound for the increment. Every squarefree modulus formed from at most 15 labels \(S_q\) is at most \(H\) since \(p^{15}\le H\) for each such \(p\). Temporarily retain only \(q\le M^{1-\theta}\) with fixed \(\theta>0\). By Mertens the omitted source contribution is at most \(M\sum_{q>M^{1-\theta}}1/q=O(\theta M)+o(M)\). For the remaining primes \(H\ge M^\theta\) and \(s=\sum_{p\in S_q}1/p\le L\).

## A common Bernoulli model with a strict margin

Partition small-prime profiles by price \(t=t_0+\sum_{p\le y}w_pv_p(v)\). When \(t\ge1\) the target increment equals \(\ell\) while the source increment is at most \(\ell\). Thus it suffices to transfer multiples of \(q\) with this profile indicator. When \(t<1\) round \(t\) on a fixed grid of mesh \(1/J\) and denote the cell indicator by \(b\). Both increments are 2-Lipschitz in \(t\). Across the cells, sum one error bound per position. Summing over \(q\) gives \(O(M/J)\) since \(Q\) has at most one prime up to \(\sqrt M\) and the others have reciprocal sum \(O(1)\). Fix \(d=1-t\in[0,1]\) in each cell. For a weight \(b\) write \(\beta\) for its mean in the independent geometric model of the small-prime valuations.

On the quotients compare \(D_d(W,\ell)\) and \(D_{1+d}(W,\ell)\) with \(W=\sum_{p\in S_q}w_p\mathbf1_{p\mid v}\). In the common model of independent indicators of probabilities \(r_p=1/p\) their difference is
\[
 G(W,\ell,d)=D_d(W,\ell)-D_{1+d}(W,\ell)\ge0.
\]
It is nondecreasing in \(\ell\) since increasing \(\ell\) integrates a nonnegative difference of threshold indicators.

Put \(u=\min(\ell,d)\). Partition the labels into \(A=\{p:w_p\ge d-u/2\}\) and the rest \(C\) with reciprocal masses \(a,c\). On a mask consisting of a single label from \(A\), we have \(G(W,u,d)\ge u/2\): at least half the increment is beyond the target threshold while \(W+u\le1+d\) on the source. On a mask consisting of two labels from \(C\) we have \(G(W,u,d)=u\), since their total weight is at least one and therefore at least \(d\), while \(W+u\le2d\le1+d\). On the empty mask at the full \(\ell\) the difference is \((\ell-d)_+\) because \(0\le\ell\le1\).

The model probability of the empty mask satisfies \(P_0=\prod_{p\in S_q}(1-r_p)\ge1/14\) for large \(M\). Indeed \(\log P_0\ge-s-O(\sum_{p>y}p^{-2})\ge-L-o(1)\) and \(e^L<14\). The probabilities of the two disjoint types of one- and two-label masks are at least \(P_0a\) and \(P_0(c^2-o(1))/2\). Diagonals have mass at most \(\sum_{p>y}p^{-2}=o(1)\). Using \((a+c)^2\le(a+1)(a+c^2)\le(L+1)(a+c^2)\) gives
\[
 \mathbb E_{\mathrm{ind}}G(W,\ell,d)
 \ge \frac{u s^2}{28(L+1)}+\frac{\ell-u}{14}-o(1)
 \ge\frac{\ell s^2}{28(L+1)}-o(1),
\tag{3}
\]
where the last step uses \(s^2\le L^2\le2(L+1)\). The errors are uniform in the local masses, profile and increment.

## Polynomial bounds of degree 15

Let \(f\) be any function of the set of present exterior labels with values in \([0,\ell]\), for instance either function under comparison. For each set \(E\) put \(c_E=\sum_{D\subseteq E}(-1)^{|E\setminus D|} f(D)\). Write \(P(B)=\sum_{E\subseteq B,\,|E|\le14}c_E\) for the truncated polynomial on mask \(B\), \(n=|B|\). If \(n\le14\), Möbius inversion gives \(P(B)=f(B)\). For \(n\ge15\), grouping equal \(f(D)\) and using alternating binomial sums gives
\[
 P(B)=\sum_{j=0}^{14}(-1)^{14-j}\binom{n-j-1}{14-j}
       \sum_{D\subseteq B,\,|D|=j} f(D).
\]
For each \(j\le14\),
\[
 \binom nj\binom{n-j-1}{14-j}
 \le\binom nj\binom{n-j}{15-j}
 =\binom n{15}\binom{15}j.
\]
Summing \(\binom{15}j\) over either parity gives \(2^{14}\). Since \(0\le f\le\ell\), the positive and negative contributions to the truncated polynomial have absolute values at most \(\ell2^{14}\binom n{15}\). Hence
\[
 P-\ell2^{14}\binom n{15}\le f\le P+\ell(2^{14}+1)\binom n{15}.
 \tag{4}
\]
Each bound differs from \(f\) by at most \(\ell(2^{15}+1)\binom n{15}\). Both are polynomials of degree at most 15 in prime indicators with coefficients bounded by an absolute constant.

In the common model the mean is \(\binom n{15}\le s^{15}/15!\). Use the lower polynomial for the target and the upper one for the source. By (3)–(4) the difference of their model means is at least
\[
 \frac{\ell s^2}{28(L+1)}-
       \frac{2\ell(2^{15}+1)s^{15}}{15!}-o(1)\ge-o(1),
\]
where \(2(2^{15}+1)L^{13}/15!<1/[28(L+1)]\) is checked exactly. By the [compatible-monomial lemma](SubpowerCore_RU.md) each small-profile multiplier \(b\) transfers both means to their quotient intervals with the same common factor \(\beta\) and error \(o(1)\). All moduli of degree at most 15 are compatible by (1). Thus the target increment on multiples of \(q\) covers the source increment up to \(o(M/q)\) for a fixed profile grid and \(\theta>0\).

Summing over \(q\) costs \(o(M)\) since \(\sum_{q\in Q}1/q=O(1)\). Then send \(J\to\infty\) and \(\theta\to0\) to their limits, add the base comparison and restore valuations. This proves (2).

File `SeparatedBands.lean` checks superadditivity, monotonicity and the difference bounds on empty, singleton and two-label masks, the Cauchy bound for \(a,c\), the rational exponential bound and the factorial budget. Möbius truncation, profile transfer and summation are proved above. The general mixed support without (1) remains open.

## Several exterior labels on one source element

The same argument gives a rule for adjoining an arbitrary class \(Q\) to any price system on \(S\) and the small core that already satisfies the comparison. Take fixed \(\gamma\in[0,1)\), assume \(\Delta=1-\gamma\), all positive prices on \(S\) in \([a,\Delta]\) with fixed \(a>0\), and \(\sum_{q\in Q}1/q=O(1)\). On each \(v\le M\) assume the sum of prices of distinct labels \(Q\) at \(v\) after deleting one largest price is at most \(\gamma\). Then there exists a fixed integer \(D=D(a,\Delta)\) such that \(p^Dq\le M\) on every compatible pair \(p\in S,q\in Q\) preserves the comparison after adjoining \(Q\).

On a canonical row telescope the increments over its \(Q\) labels in increasing order of their prices. Each preceding load from \(Q\) is at most \(\gamma\), so monotonicity in the base load bounds the contribution above by \(\sum_q \mathbf1_{q\mid v}D_{2-\gamma}(B(v),w_q)\). The target contribution is still at least \(\sum_q\mathbf1_{q\mid v}D_1(B(v),w_q)\). On the profile slice compare \(D_d\) and \(D_{d+\Delta}\). At \(t\ge1\) the same linear transfer applies.

Suppose \(K=\lceil1/a\rceil\) and let fixed \(L\ge1\) bound the reciprocal mass of \(S\), for example \(L=1+1.263/a\) after excluding large weighted masses. The normalized model probability of the empty mask is at least \(c_0=e^{-L}/2\) for large \(M\). Put \(u=\min(\ell,d,\Delta)\). If \(u>0\) then for each price \(w\in[a,\Delta]\) there is \(1\le k\le K\) with
\[
 d-u/2\le kw\le d+\Delta-u/2.
\]
Take the first \(k\) attaining the lower bound, since the increment at that step is at most \(\Delta\). Assign each label its class \(k\) and choose a class of largest reciprocal mass, which is at least \(s/K\). On a mask consisting of precisely \(k\) labels from this class and none from another class, the weight \(W\) lies in the indicated interval. The difference \(D_d(W,u)-D_{d+\Delta}(W,u)\) is at least \(u/2\) there. When \(W\le d\) the source threshold has yet to be crossed. When \(W\ge d\) the target increment is full and the source pays at most half.

The model probability of this mask type is at least
\[
 c_0\frac{(s/(KL))^K}{K!}-o(1).
\]
Indeed, for class mass \(s_k\) the \(k\)-element candidates in the class contribute mass \(s_k^k/k!-o(1)\), with repeated labels costing \(o(1)\) by \(\sum p^{-2}=o(1)\). Use \(s_k\ge s/K\), \(s_k\le L\), \(L\ge1\) and \(k\le K\). On the empty mask at full price \(\ell\) the difference equals \(\min((\ell-d)_+,\Delta)\ge\Delta(\ell-d)_+\). On other masks increasing \(u\) to \(\ell\) can only increase the difference. Since \(u\ge\Delta\min(\ell,d)\), the combined model margin is at least
\[
 c\ell s^K-o(1),\qquad
 c=\frac{c_0\Delta}{2K!(KL)^K}.
\]
This holds also at \(u=0\), when the empty mask suffices or \(\ell=0\). If \(s=0\) the same bound holds.

The degree-\(D-1\) Möbius truncation and corrections of degree \(D\) apply as before with \(15\) replaced by \(D\). Choose any fixed \(D>K\) with \(2(2^D+1)L^{D-K}/D!<c\), possible by factorial growth. Profile transfer and the decomposition into increments give the desired comparison.

For example, if \(Q\subseteq(M^{1/3},M]\), a canonical row has at most two of its labels. If the product of any distinct labels \(q,q^{\prime}\in Q\) with prices exceeding \(1/4\) always exceeds \(M\), then with \(w_p\in[1/2,3/4]\) on \(S\) one can take \(\gamma=1/4\). Prices of expensive labels on \(Q\) may reach one. The base comparison for \(S\) is already known. Here one can take \(L=127/50\), \(c_0=1/14\), \(K=2\) and \(D=18\). In particular \(S\subseteq(y,M^\alpha]\) and \(Q\subseteq(M^{1/3},M^{1-18\alpha}]\) work for each fixed \(0<\alpha<1/27\). Lean also checks the pointwise comparison on the weight interval and the exact empty-mask increment for arbitrary \(\Delta\).
