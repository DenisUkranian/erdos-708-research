# Mixed prices from one half to one without a fixed power cutoff

**Theorem.** Let \(y=y(M)\to\infty\), let \(P\subseteq[y,M]\) be any set of primes, take \(w_p\in[1/2,1]\) on \(P\) with \(X(v)=\sum_{p\in P}w_pv_p(v)\), and let \(I\) be an interval of \(M\) consecutive positive integers. Uniformly in \(P,w,I\),
\[
 \sum_{a=1}^M(X(a)-2)_+\le\sum_{b\in I}(X(b)-1)_++o(M).
 \tag{1}
\]
In the dual reduction of problem 708, when \(|A|\asymp M\) this excludes the indicated prices on any exterior support. Fixed nonzero small-prime prices or exterior prices strictly between zero and \(1/2\) require further arguments.

## Reduction to two prices and bounded mass

Initially count distinct primes. Restoring powers costs the source hinge at most \(M\sum_{p\ge y}1/(p(p-1))=o(M)\) and can only increase the target hinge. Independently round each price to \(1/2\) or \(1\) preserving its mean. With at most one label the target hinge vanishes, and with two or more labels all possible loads are at least one and its hinge is affine. The source hinge is convex. It suffices to prove (1) for every rounded system.

Write \(m=\sum_{p\in P}w_p/p\). When \(m\ge 3-\sqrt3\), lower auxiliary prices to reciprocal mass \(m_*=3-\sqrt3\) and independently thin the primes with these retention probabilities. If \(K\) counts surviving labels on a canonical row, then \(\min(K,2)\ge K-\binom K2/3\). Concavity of the cap and monotonicity in the prices give
\[
 \mathbb E_{[1,M]}\min(X,2)\ge m_*-m_*^2/6-o(1)=1-o(1).
\]
The first-moment error is bounded by \(\pi(M)/M\) and pair counts are bounded above using reciprocal products. Since \(\min(X(b),1)\le1\) and the linear sums of distinct labels in the two windows differ by \(o(M)\), this proves (1). Assume \(m<m_*\), so \(\sum_{p\in P}1/p\le2m< L=127/50\). For the set \(U\) of unit-price primes the exact identity is
\[
 m=\tfrac12\Big(\sum_{p\in P}1/p+\sum_{q\in U}1/q\Big).
 \tag{2}
\]

Let \(N\) count primes from \(P\) dividing a row and \(k\) count those from \(U\). Its doubled load is \(N+k\). We have
\[
 (N+k-2)_+=(N-2)_++k\mathbf1_{N\ge2},\qquad
 (N+k-4)_+\le(N-4)_++k\mathbf1_{N\ge4}+\tfrac23k\mathbf1_{N=3}.
 \tag{3}
\]
The last relation follows from \((k-1)_+\le2k/3\) for \(k\le3\). The base and additional comparisons use different anchoring primes.

## Additional transfer for a unit-price label

Fix \(q\in U\), divide its multiples by \(q\), and put \(H=M/q\). Let \(R=P\setminus\{q\}\), let \(N'(v)\) count the \(R\)-divisors of \(v\), and let \(Z(v)\) count those up to \(\sqrt H\). Set \(s=\sum_{p\in R,p\le\sqrt H}1/p\). A positive source contribution requires \(H\ge y^2\). On the canonical window \(N'=Z+Y\) with \(Y\in\{0,1\}\). The normalized mean of \(Y\) is at most \(L-s\) since all these labels exceed \(\sqrt H\). Define \(h(n)=\mathbf1_{n\le1}+\tfrac13\mathbf1_{n=2}\). The canonical proportion for the extra contribution \(q\) in (3) equals the mean of \(1-h(N')\) up to \(O(1/H)\) under the full normalization by \(H\).

Let \(z\) be a nonnegative integer and \(e\in\{0,1\}\). Three pointwise minorants are
\[
\begin{aligned}
 h(z+e)&\ge h(z+1)\ge 1-2z/3+\binom z2/3-\binom z4/3,\\
 h(z+e)&\ge h(z+1)\ge 1-2z/3+\binom z2/3-(\binom z3+\binom z4)/15,\\
 h(z+e)&\ge 1-z/2+\binom z2/6-\binom z4/30-e/6.
\end{aligned}
 \tag{4}
\]
Check \(z\le7\) by substitution. From \(z\ge7\) onward the right-hand sides decrease by Pascal's identity. On the source the first two factorial moments of \(Z\) are \(s+o(1)\) and \(s^2/2+o(1)\), since all pair moduli are at most \(H\), integer-part errors sum to \(O(\pi(\sqrt H)^2/H)=o(1)\), and diagonal mass is \(o(1)\). For higher moments the upper bounds are \(s^j/j!\). Thus \(\mathbb E_{[1,H]}h(N')\) is at least the maximum of the following expressions up to \(o(1)\).
\[
 F_4(s)=1-2s/3+s^2/6-s^4/72,quad
 F_2(s)=1-2s/3+s^2/6-s^3/90-s^4/360,quad
 F_L(s)=1-s/2+s^2/12-s^4/720-(L-s)/6.
 \tag{5}
\]

When \(s\le24/25\) the target proportion of labels \(N'>0\) is at least \(s-s^2/2-o(1)\) by two-term Bonferroni on \(Z\). This suffices by \(F_4(s)+s-s^2/2-1=s(1-s-s^3/24)/3\ge0\). For larger \(s\) bound the target complement by a Selberg square.

Take all squarefree \(d\le D_H=\sqrt H/(\log H)^3\) composed of at most three active small primes, including 1. Let \(Y_p(v)=\mathbf1_{p\mid v}\), \(r_p=1/p\) and
\[
 L_0(v)=\sum_d\prod_{p\mid d}\frac{r_p-Y_p(v)}{1-r_p},\qquad
 G=\sum_d\prod_{p\mid d}\frac{r_p}{1-r_p}.
\]
On \(Z=0\) we have \(L_0=G\). In the independent Bernoulli model with probabilities \(r_p\) these monomials are orthogonal and \(\mathbb E L_0^2=G\). Expanding the square on a window of length \(H\), each indicator monomial mean differs from the model by at most \(1/H\). The sum of absolute coefficients of each term \(L_0\) is at most \(3^3\), and the number of terms is \(\le D_H\), giving error \(o(1)\). Thus the target satisfies \(\Pr(N'=0)\le\Pr(Z=0)\le1/G+o(1)\).

To lower-bound \(G\) define normalized cost \(x=2\log p/\log H\in[0,1]\) and mass \(1/p\) and compare the cost distribution with the measure \(dx/x\) on \([e^{-s},1]\). For \(0<d\le1\) its first cumulative mass is at least \((s-\log(1/d))_+-o(1)\) by Mertens, uniformly in \(d\) having nonzero comparison mass, since \(s\le L\) and \(d\ge e^{-L}\). At mass rank \(t\in[0,s]\) the actual cost is therefore at most \(e^{t-s+o(1)}\) apart from a terminal interval of rank length \(o(1)\). For two- or three-cost sums in \(G\) we may count any comparison region with cost sum \(\le1\). Discard a band \(o(1)\) near total cost one to accommodate the rank error and the factor \((\log H)^3\) in \(D_H\). Its comparison measure is \(o(1)\) since the density is \(1/x\le e^L\). Repeated primes cost \(o(1)\) since \(\sum_{p\ge y}p^{-2}=o(1)\). Weight \(1/(p-1)\) in \(G\) is at least \(1/p\). Single-prime mass is at least \(s-o(1)\) by Mertens.

For pairs count both costs up to \(1/2\), then one cost up to \(1/2\) in bands with upper endpoints \(i/200\), \(i=50,\dots,100\) and the other from \((1/2,1-i/200]\). The first region has comparison mass \((s-\log2)^2/2\) for unordered pairs since \(s\ge24/25\). In the second put \(c_i=(s-\log(200/i))_+\) for \(i\ge50\) and \(c_{49}=0\). Summing \(\sum_{i=50}^{100}(c_i-c_{i-1})\log(2(1-i/200))\) by parts gives \(\sum_{i=50}^{99}c_i\log((200-i)/(199-i))\).

For triples partition the comparison costs into bands \(((i-1)/12,i/12]\), \(i=1,\dots,10\), taking ordered triples with \(i+j+k\le12\). Divide the sum of mass products by six. For a computable lower bound replace \(\log(12/i)\) by its rational upper bound \(u_i\) and the band masses by increments \(a_i=(s-u_i)_+-(s-u_{i-1})_+\), where \((s-u_0)_+=0\). This shifts the cumulative mass toward larger indices. To preserve total mass \(s\) place all missing mass in band 12, which participates in no admissible triple. Admissibility is monotone in each index. For pairs use rational lower or upper bounds on the logarithms in the corresponding directions. Write \(G_0(s)\) for the resulting lower bound on \(1+s+\text{pairs}+\text{triples}\). It is nondecreasing in \(s\) because each rational increment \(a_i\) is nondecreasing.

The following inequalities have the exact rational certificate `RootedMixedFull.lean`.
\[
\begin{array}{ll}
 1/G_0(s)\le\max(F_4(s),F_2(s),F_L(s)),&24/25\le s\le13/10,\\
 1/G_0(s)\le\max(F_4(s),F_2(s),F_L(s))+1/56,&13/10\le s\le127/50.
\end{array}
 \tag{6}
\]
On each grid cell use the lower endpoint for \(G_0\). Up to \(s=13/10\) all three polynomials decrease: derivative upper bounds are \(-2/3+s/3\) for the first two and \(-1/3+s/6\) for the third. Evaluate them at the upper endpoint on the low cells. On the high cells, for \(F_j\) use the lower endpoint in each nondecreasing added term, the upper endpoint in each nondecreasing subtracted term, and the lower endpoint for \(-(L-s)/6\). The finite series \(2\sum_{j=0}^{31}t^{2j+1}/(2j+1)\), \(t=(u-1)/(u+1)\) certifies each logarithm with tail at most \(2t^{65}/(65(1-t^2))\). Low cells have width \(1/2000\) and high cells \(1/500\). The file records the ranges, rounding directions and band triples.

Consequently, for every \(q\in U\) the additional source-minus-target difference is at most \(o(H)\) for \(s\le13/10\) and \(H/56+o(H)\) otherwise. If the latter category occurs then \(\sum_{p\in P}1/p>13/10\). Identity (2) gives \(\sum_{q\in U}1/q<L-13/10\) and bounds the total additional cost after division by \(M\) by \((L-13/10)/56+o(1)\). Otherwise the cost is \(o(1)\). The errors sum uniformly since \(H\ge y^2\) for sources with positive contribution and the support has reciprocal mass at most \(L\).

## Base transfer and an early margin

Order the primes \(P\) increasingly and let \(N_{<q}(v)\) count preceding labels on the row. The exact base-hinge decompositions in (3) sum over \(q\in P\) the multiples of \(q\) with \(N_{<q}\ge4\) on the source and \(N_{<q}\ge2\) on the target. For any subsystem of anchoring primes \(q\) the corresponding source sum is at most the target sum with total error \(o(M)\). Here is the two-spare-prime argument for arbitrary \(y\to\infty\).

At a source row carrying four preceding labels select the two smallest \(p_1<p_2<q\), set \(r=p_2\) and \(d=qp_1p_2\), and write the row as \(d w\ell\), where \(w\) is the full \(r\)-smooth part of the quotient after dividing by \(d\). Then \(\ell\) is composite without prime factors \(\le r\). For fixed \(d,w\) the quotient window has length \(J_0=M/(dw)\ge r^2\). In every such window the number of \(r\)-rough integers is at least the number of canonical \(r\)-rough composites up to \(J_0\) with error \(o(J_0/\log r)\), uniformly for \(r\to\infty\). For bounded \(v=\log J_0/\log r\) this is the [Buchstab and lower linear-sieve comparison](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) with \(e^{-\gamma}f(v)\ge\omega(v)-1/v\) and sieve level \(J_0/\log^C J_0\). For \(v\ge V\) the fundamental lemma at level \(\sqrt{J_0}\) gives the total rough count on both windows with relative error \(\varepsilon(V)\to0\) and additive error \(O(\sqrt{J_0}\log^C J_0)=o(J_0/\log r)\). The main term \(J_0\prod_{p\le r}(1-1/p)\asymp J_0/\log r\) is common. Take \(r\to\infty\) at fixed \(V\), then \(V\to\infty\), giving the uniform form.

At fixed \(q\) the target classes indexed by \(p_1,p_2,w\) are disjoint. The factor \(w\) contains no omitted label smaller than \(r\) and \(\ell\) has no prime factor up to \(r\), so the two smallest preceding labels and the smooth part can be recovered from the row. Summing \(1/w\) over all \(r\)-smooth \(w\) gives \(\prod_{p\le r}(1-1/p)^{-1}\ll\log r\). Also \(\sum_{q,p_1,p_2}1/(qp_1p_2)\le L^3/6\). The total class error is \(o(M)\).

If a costly additional label from (6) exists then the reciprocal mass of \(P\) up to \(M^{1/4}\) is at least \(13/10-\log2-o(1)>3/5\). Its small primes lie below \(\sqrt{M/q}\le\sqrt M\) and the full reciprocal mass of primes in \((M^{1/4},\sqrt M]\) is \(\log2+o(1)\). Take initial labels \(q\le M^{1/4}\) up to cumulative mass \(b=3/5\). For each one put \(t=\sum_{p<q,p\in P}1/p\). On the quotient window \(H=M/q\) all predecessor pair and triple moduli are admissible, and the total integer-part error is \(O(\pi(M^{1/4})^3/H)=o(1)\) since \(H\ge M^{3/4}\). Thus
\[
 \Pr_I(N_{<q}\ge2\mid q\mid v)\ge t^2/2-t^3/3-o(1),
 \qquad
 \Pr_{[1,M]}(N_{<q}\ge4\mid q\mid v)\le t^4/24+o(1).
\]
The first bound follows from \(\mathbf1_{k\ge2}\ge\binom k2-2\binom k3\) and the second from counting multiples of canonical quadruples. Dividing by \(H\) gives the conditional normalization up to \(o(1)\). The label increments \(1/q\le1/y\) are a Riemann sum, so after division by \(M\) the base-transfer margin is at least
\[
 \int_0^b(t^2/2-t^3/3-t^4/24)\,dt
 = b^3/6-b^4/12-b^5/120
 > (L-13/10)/56.
\]
Lean checks the final comparison exactly. Apply the subsystem transfer to every other base label, retaining this margin. It covers all costly additional contributions in (6). If there are none, base transfer on the whole support suffices. Equation (3) and restoration of prime powers give (1).

For problem 708 with \(A\subset[2,M]\), the bound \(X(a)-2\le(X(a)-2)_+\) gives \(\sum_A X-\sum_I(X-1)_+\le2|A|+o(M)\) for the indicated price vectors. The general small-core case and mixtures with exterior prices below \(1/2\) require further estimates. Lean checks the finite rational comparisons, logarithmic intervals, triple enumeration and the finite part of (4). The proof of the analytic steps uses Mertens' theorem, the fundamental lemma and the lower linear sieve.
