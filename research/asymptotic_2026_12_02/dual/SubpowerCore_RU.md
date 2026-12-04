# Prices between one half and one with a growing small-prime core

**Theorem.** Let \(y=M^{o(1)}\). Give the primes \(p\le y\) arbitrary prices \(w_p\in[0,1]\) and, for \(y<p\le M\), allow \(w_p=0\) or \(w_p\in[1/2,1]\). Write \(X(v)=\sum_{p\le M}w_p v_p(v)\). For each interval \(I\) of \(M\) consecutive positive integers and each \(t_0\ge0\),
\[
 \sum_{v=1}^M(t_0+X(v)-2)_+
 \le\sum_{v\in I}(t_0+X(v)-1)_++o(M).
 \tag{1}
\]
The error is uniform over shifts and prices for any given upper bound on \(\log y/\log M\) tending to zero. The core may, for example, include every prime up to \(\exp((\log M)^{0.9})\).

We use the [comparison without a core](RootedMixedFull_RU.md), including its \(G_0(s)^{-1}\) certificate and separate comparisons for the base and additional terms. First we introduce a multiplier depending on the small-prime profile, then restore the core load.

## Small-prime profiles and admissible monomials

Enlarge \(y\) to \(\max(y,\log M)\) if necessary. For a window of integers of real length \(H\ge M^\eta\) with fixed \(\eta>0\), the joint law of \((v_p(v))_{p\le y}\) differs in total variation by \(o(1)\) from independent geometric variables with tails \(p^{-j}\). This is the [uniform small-profile estimate](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/unrestricted_shifts_2026_11_26/SUBPOWER_PROFILES.md). It holds for the full profile by first truncating at a fixed valuation level \(J\), using the uniform mismatch probability \(\le\sum_p p^{-J-1}+\pi(y)/H\), and sending \(J\) to infinity. For any multiplier \(b=b((v_p)_{p\le y})\in[0,1]\) write \(\beta\) for its model mean. It depends on \(M,b\) and is the same for all windows.

Suppose the exterior support \(P\subseteq(y,M]\) has reciprocal mass \(\sum_{p\in P}1/p\le L_1\) for fixed \(L_1\). For fixed degree \(D\) and arbitrary coefficients \(|c_E|\le C\) indexed by \(E\subseteq P\) with \(|E|\le D\), write \(d_E=\prod_{p\in E}p\) for the squarefree modulus. On any window \(J_H\) of length \(H\ge M^\eta\) we have
\[
 \frac1H\sum_{v\in J_H} b(v)
   \sum_{\substack{|E|\le D\\d_E\le H}} c_E\mathbf1_{d_E\mid v}
 =\beta\sum_{\substack{|E|\le D\\d_E\le H}}\frac{c_E}{d_E}+o(1).
 \tag{2}
\]
For \(d_E\le H^{1-\theta}\) with fixed \(\theta>0\), divide by \(d_E\). The small profile is unchanged and the quotient window has length \(H/d_E\ge M^{\eta\theta}\). In the original normalization the profile and endpoint errors together are \(o(1)/d_E\). We can sum because \(\sum_{|E|\le D}1/d_E\le e^{L_1}\).

In the tail \(H^{1-\theta}<d_E\le H\) the normalized count of each monomial in any window is at most \(2/d_E\). Fix all its primes except the largest \(p\) and write \(d'\) for their product. Then \(p\ge H^{(1-\theta)/D}\) and \(p\in(H^{1-\theta}/d',H/d']\). Mertens' estimate bounds the reciprocal mass in this intersection by \(O_D(\theta)+o(1)\) uniformly in \(d'\): the \(\log p/\log H\) exponent interval has width at most \(\theta\) and lower endpoint at least \((1-\theta)/D\). Summing the other primes costs \(O_{D,L_1}(1)\). Take \(M\to\infty\) followed by \(\theta\to0\) to obtain (2) uniformly in \(b\), \(H\), \(c_E\) and the windows.

## Exterior comparison with a profile multiplier

Let \(Z(v)=\sum_{p\in P}u_p\mathbf1_{p\mid v}\) with \(u_p\in[1/2,1]\). Under the preceding assumptions on \(P,b\) we prove
\[
 \sum_{v=1}^M b(v)(Z(v)-2)_+
 \le\sum_{v\in I}b(v)(Z(v)-1)_++o(M).
 \tag{3}
\]
It suffices to use prices \(1/2,1\), by rounding each price randomly while preserving its mean. The multiplier \(b(v)\) is fixed on each row. The target hinge is affine with two or more labels and zero with at most one. The source hinge is convex.

If \(\sum_{p\in P}u_p/p\ge m_*=3-\sqrt3\), lower auxiliary prices to reciprocal mass \(m_*\), thin the labels independently according to these prices, and apply \(\min(N,2)\ge N-\binom N2/3\) and concavity of the cap. Formula (2) for \(H=M\) and monomials of degrees one and two gives a canonical mean of \(b\min(Z,2)\) at least \(\beta(m_*-m_*^2/6)-o(1)=\beta-o(1)\). Pairs with modulus above \(M\) are absent from the canonical window, and the remaining positive pair sum is \(\le m_*^2/2\). On the target \(b\min(Z,1)\le b\), with mean of the upper bound equal to \(\beta+o(1)\). Formula (2) at degree one compares the linear terms \(bZ\), proving (3) in this case.

Otherwise the initial normalized mass is below \(m_*\), and the mass of \(P\) is below \(L=127/50\) regardless of the initial \(L_1\). In the notation of the core-free comparison, twice the external weight equals \(N+k\) where \(N\) counts all external labels and \(k\) counts the unit labels. Multiplying both decompositions in equation (3) of that comparison by \(b(v)\) preserves their directions.

**Additional labels.** For a unit label \(q\) take the quotient window of length \(H=M/q\) and use \(b(qv)=b(v)\). First take \(q\le M^{1-\eta}\). On the source window the number of other labels is \(Z_0+Y\), where \(Z_0\) counts labels up to \(\sqrt H\) and \(Y\in\{0,1\}\) counts the rest. By (2) the first and pair moments and the upper bounds for higher moments of \(Z_0\), as well as the mean bound for \(Y\), all acquire a multiplier \(\beta\) up to \(o(1)\). In higher source moments moduli \(d>H\) give zero, while the sum of \(1/d\) over admissible moduli is bounded by the full elementary symmetric polynomial. For \(s\le24/25\) the same (2) gives the weighted Bonferroni lower bound. Thus the \(F_4,F_2,F_L\) bounds and the small-mass estimate from the core-free proof retain a multiplier \(\beta\).

For \(s\ge24/25\) use the same square \(L_0(v)^2\) with moduli \(d,e\le\sqrt H/(\log H)^3\), each with at most three prime factors. Every resulting monomial \(E\) satisfies \(d_E\mid[d,e]\le H\), has degree at most six, and has bounded coefficient. Indeed, for a fixed union \(V\) of the supports of \(d,e\) we have \(E\) contained in \(V\) with \(|V|\le6\). Each \(p\in V\setminus E\) contributes a constant term at least once, yielding a factor \(1/p\). Each denominator \((1-1/p)^{-1}\le2\) occurs at most twice. There are at most nine choices per prime for its presence and indicator in the two factors. The sum of the absolute coefficient contributions for \(E\) is therefore at most
\[
 36^6\sum_{\substack{V\supseteq E\\|V|\le6}}\prod_{p\in V\setminus E}1/p
 \le36^6 e^L.
\]
By (2) the filtered mean of the square equals \(\beta\) times its independent Bernoulli mean, up to a vanishing error. The Bernoulli mean is \(G\) by orthogonality. Thus the target mean satisfies \(b\mathbf1_{Z_0=0}\le\beta/G+o(1)\), and the geometric lower bound \(G\ge G_0(s)-o(1)\) still applies.

As in the core-free case, each \(q\le M^{1-\eta}\) has conditional cost at most \(o(1)\) for \(s\le13/10\) and \(\beta/56+o(1)\) for \(s>13/10\), normalized by \(H\). Sum the errors with weights \(1/q\) of bounded total mass. Unit primes \(q>M^{1-\eta}\) cost at most \(M\sum_{q>M^{1-\eta}}1/q=O(\eta M)+o(M)\) on the source, with nonnegative target contributions. If a costly label appears among the \(q\), the support has mass greater than \(13/10\). The identity \(m=(\sum_{p\in P}1/p+\sum_{q\in U}1/q)/2\) bounds the total cost of such labels by \(\beta(L-13/10)M/56+o(M)\).

**Base term.** Partition by the two smallest preceding primes and the smooth part \(w\) as in the core-free proof. This also works with \(b\). On each class \(d w\ell\) all primes \(\le y\) occur only in \(w\), because \(d\) consists of exterior labels and \(\ell\) has no prime divisor \(\le r\) when \(r>y\). The common multiplier \(b(w)\) belongs to \([0,1]\), so the comparisons persist. Any subfamily of base anchors has total deficit at most \(o(M)\).

If an additional label is costly, Mertens' estimate from the core-free proof gives reciprocal mass exceeding \(3/5\) up to \(M^{1/4}\). For each early reserve label \(q\le M^{1/4}\) with cumulative predecessor mass \(t\) apply (2) on \(H=M/q\ge M^{3/4}\). All predecessor pair and triple moduli are at most \(H\). The pointwise comparisons and the count of source quadruples thus give an extra contribution at least \(\beta(t^2/2-t^3/3-t^4/24)-o(1)\) in the normalization by \(H\). Riemann sums give an early margin of \(\beta\cdot 3069M/125000-o(M)\). The exact inequality \(3069/125000>(L-13/10)/56\) pays for costly labels even if \(\beta\) tends to zero. All other base anchors have total deficit \(o(M)\). If there is no costly label, apply the base transfer to every anchor. The remaining error is \(O(\eta M)+o(M)\), and \(\eta\to0\) proves (3).

## Restoring the core

Write \(T(v)=t_0+\sum_{p\le y}w_p v_p(v)\) and \(W(v)=\sum_{p\in P}w_p\mathbf1_{p\mid v}\). Replacing exterior valuations by indicators only decreases the target hinge and costs the source at most \(M\sum_{p>y}1/(p(p-1))=o(M)\). If \(\sum_{p\in P}w_p/p\ge m_*\) the canonical mean of \(\min(T+W,2)\ge\min(W,2)\) is at least \(1-o(1)\) by the preceding unfiltered second-moment argument, whereas on the target \(\min(T+W,1)\le1\). Counting multiples shows that the target linear mean of \(T+W\) dominates the canonical mean, proving (1). We may therefore assume \(\sum_{p\in P}1/p<L\).

Put \(t(v)=\min(T(v),1)\). The target hinge equals \((T-1)_++(t+W-1)_+\) and the source hinge is at most \((T-1)_++(t+W-2)_+\). The target total of the common term \((T-1)_+=T-t\) dominates its canonical total up to \(o(M)\) by counting multiples for \(T\) and transferring the bounded small-profile function \(t\).

Fix an integer \(J\). Round \(t\) to the grid \(0,1/J,\dots,1\) within \(1/J\). Both hinges are 1-Lipschitz, so the cost is at most \(2M/J\). In each cell the profile indicator \(b(v)\) fixes the grid value \(t_j\). For \(t_j=1\) the target exterior hinge is \(W\) and the source hinge is at most \(W\). Apply (2) at degree one.

For \(t_j<1\) put \(a=1-t_j\), \(u_p=\min(w_p/a,1)\in[1/2,1]\), \(Z=\sum_P u_p\mathbf1_{p\mid v}\) and \(R=\sum_P(w_p-a)_+\mathbf1_{p\mid v}\). We have \(W=aZ+R\), and \(R>0\) implies \(Z\ge1\). Consequently
\[
 (t_j+W-1)_+=R+a(Z-1)_+,
 \qquad
 (t_j+W-2)_+\le R+a(Z-2)_+,
\]
since \(1+a\ge2a\). Compare \(bR\) by (2) and use (3) to compare \(b(Z-2)_+\) with the target \(b(Z-1)_+\). Sum over the finitely many cells, then let \(J\to\infty\). This proves (1) for arbitrary prices in the exterior range \([1/2,1]\), arbitrary core prices at the stated scale and arbitrary constant \(t_0\).

The Lean file `GrowingCore.lean` checks the algebra of capping the core, scaling the hinge, normalizing at a fixed threshold, and the one-sided Lipschitz bound. The numerical grids and margin are checked in `RootedMixedFull.lean`. Mertens' estimate, the linear sieve, profile transfer and the limits are supplied by the written proof.
