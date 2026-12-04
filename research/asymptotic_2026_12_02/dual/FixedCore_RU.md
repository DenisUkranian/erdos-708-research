# Arbitrary prices on a fixed set of small primes

**Corollary of the comparison without a power cutoff.** Let \(\mathcal C\) be a fixed finite set of primes and \(y(M)\to\infty\). Allow positive prices on \(\mathcal C\) and arbitrary primes \(p\ge y(M)\). On \(\mathcal C\) the prices are arbitrary in \([0,1]\), while the other positive prices belong to \([1/2,1]\). For \(X(v)=\sum_p w_pv_p(v)\) and any positive interval \(I\) of length \(M\),
\[
 \sum_{a\le M}(X(a)-2)_+
 \le \sum_{b\in I}(X(b)-1)_+ + o_{\mathcal C}(M).
 \tag{1}
\]
with error uniform in prices and shifts for given \(\mathcal C,y\).

## Exterior comparison within one fixed residue class

We show that the [comparison without a power cutoff](RootedMixedFull_RU.md) continues to hold when both sums are restricted to one residue class \(c\bmod D\) with \(D\) fixed and the exterior primes still \(\ge y(M)\). For large \(M\) they are coprime to \(D\). Removing repeated exterior factors on the source costs \(o(M)\), and independent rounding to \(1/2\) and \(1\) works as before.

In each quotient sum count multiples of modulus \(d\) in one residue class instead of the entire window. For multiples of \(d\) in one class modulo \(D\) with \((d,D)=1\), the count is \(H/(Dd)+O(1)\) on a window of length \(H\). Normalizing by \(H/D\) thus preserves calculations (3)–(6) in the main note, including the Selberg square. Inflating the floor error by the fixed factor \(D\) leaves it \(o(1)\). Canonical products of exterior divisors greater than \(H\) are impossible. Floor errors may also be summed when replacing exact canonical counts by upper bounds for a finite moment. For order \(j\) with \(j\ge2\) fixed and normalized mass \(K=O(1)\) consider weights \(a_p\in[0,1]\) with \(\sum a_p/p\le K\). Moduli \(\prod_{p\in E}p\le\sqrt H\) contribute \(O(\sqrt H)\) to the weighted errors. For the other moduli the largest prime \(q\) is at least \(H^{1/(2j)}\). Fix the product \(e\) of the remaining primes. There are at most \(O_j(H/(e\log H))\) admissible \(q\) by Chebyshev's bound. The weighted sum over \(e\) is bounded by \(K^{j-1}/(j-1)!\). This gives \(o(H)\). The argument also applies to the initial large-mass branch where the threshold is applied to thinned weights \(a_p\) of bounded mass. The difference of the linear sums in the chosen class is still at most \(O(\pi(M))\).

For the baseline two-spare-prime transfer the condition \(dw\ell\equiv c\bmod D\) is either impossible or equivalent to a single class \(\ell\equiv c_0\bmod D_0\), where \(D_0=D/\gcd(dw,D)\). If \(\gcd(c_0,D_0)>1\) there are no rough quotients for sufficiently large \(r\). For \(\gcd(c_0,D_0)=1\) we use this comparison of rough composites with rough integers:
\[
 \#\{\ell\in K:\ \ell\equiv c_0\bmod D_0,\ P^-(\ell)>r\}
 \ge
 \#\{\ell\le H:\ \ell\equiv c_0\bmod D_0,\ P^-(\ell)>r,\ \ell\ \text{composite}\}
 -o_D(H/\log r)
 \tag{2}
\]
for a positive window \(K\) of length \(H\ge r^2\) and \(r\to\infty\). Here \(P^-\) denotes the least prime divisor, with \(P^-(1)=+\infty\) as a possible convention for one.

For (2) with bounded \(v=\log H/\log r\le V\), the canonical rough count is evenly distributed among the \(\varphi(D_0)\) invertible residue classes with error \(o_{D,V}(H/\log r)\). Factor a rough integer as its largest prime \(q\) times the product \(e\) of the others, including multiplicities and \(e=1\). The prime \(q\) lies between the maximum of \(r\) and the largest factor of \(e\), and the upper endpoint \(H/e\). For fixed \(e\) the residue condition affects only \(q\bmod D_0\). The prime number theorem in arithmetic progressions for fixed \(D_0\) gives error \(o_{D,V}(H/(e\log r))\) on these intervals uniformly, by subtracting the endpoint estimates. At the boundary \(q=r\), including or excluding the endpoint changes the count by at most one, absorbed in the same uniform \(o_{D,V}\) since \(H/e\ge r\to\infty\). The sum \(1/e\) is bounded in terms of \(V\) since \(e\) has at most \(V-1\) factors in \((r,H]\) and their reciprocal mass is at most \(\log V+o(1)\). This also works when counting primes alone. On the target apply the lower linear sieve in the progression, excluding the primes dividing \(D_0\). The initial length is \(H/D_0\) and the sieve normalization acquires a factor \(\prod_{p\mid D_0}(1-1/p)^{-1}=D_0/\varphi(D_0)\). The main term from the original note is thus divided by \(\varphi(D_0)\). The inequality \(e^{-\gamma}f(v)\ge\omega(v)-1/v\) gives (2). For \(v\ge V\) the two-sided fundamental lemma at level \(\sqrt H\) in the same progressions gives equal main terms with relative error tending to zero as \(V\to\infty\). Each modulus incurs a rounding error at most one.

The partition into classes \(q,p_1,p_2,w\) and the error count are unchanged. Summing (2) incurs error \(o_D(M)\). The early integrated saving and total possible loss in the additional transfers acquire the same factor \(1/D\). This preserves the strict margin and proves the exterior comparison within the class.

## Restoring the fixed core

Cap the valuations of primes in \(\mathcal C\) at the integer level \(T\ge1\). Take \(D=\prod_{p\in\mathcal C}p^T\). The truncated core load is constant in a class modulo \(D\). Write \(s\) for this load and \(W\) for the exterior load with multiplicities. For \(s\ge1\) the source \((s+W-2)_+\) is at most \(s-1+W\), with equality on the target at threshold one. The linear sums \(W\) in the class compare with error \(o(M)\) after dropping repeated occurrences on the source and reducing the target load to its distinct-prime contribution. The remaining canonical error from repeated occurrences is \(o(M)\).

For \(s<1\) put \(h=1-s>0\), \(w'_p=\min(w_p/h,1)\) and \(R(v)=\sum_{p\mid v}(w_p-h)_+\) over the exterior primes. With distinct-prime indicators, the target satisfies
\[
 (s+W-1)_+=R+h\left(\sum_{p\mid v} w'_p-1\right)_+.
\]
If \(R>0\), one normalized price is one and the identity follows directly. If \(R=0\), factor out \(h\). On the source,
\[
 (s+W-2)_+
 \le R+h\left(\sum_{p\mid v}w'_p-2\right)_+,
\]
because \(1+h\ge2h\) and \(R\ge0\). The normalized prices again belong to \([1/2,1]\). Apply the exterior comparison within the class; the linear term \(R\) transfers with error \(O(\pi(M))=o(M)\).

Sum over all classes modulo \(D\), fixed for each \(T\), and remove the truncation. The source truncation costs at most \(M\sum_{p\in\mathcal C}p^{-T}/(p-1)\). Restoring the full core on the target only increases the hinge. First take \(M\to\infty\) for fixed \(T\), then \(T\to\infty\). This proves (1). The finite certificate is `RootedMixedFull.lean`; the progressions and removal of truncation are justified above.

## Consequence for unrestricted prime support

**Theorem.** Comparison (1) holds uniformly for any placement of nonzero prices in \([1/2,1]\). More generally it holds if prices below \(1/2\) are confined to any fixed finite set \(\mathcal C_0\).

Otherwise there is a sequence \(M_j\to\infty\) along which the difference of hinges is at least \(\eta M_j\) for fixed \(\eta>0\). The large-mass bound excludes \(m_j\ge1.263\), giving
\[
 \sum_{p\notin\mathcal C_0,\,w_{j,p}>0}1/p\le 2m_j<2.526.
\]
For each prime outside \(\mathcal C_0\) the positive-price indicator is binary. Pass to a diagonal subsequence on which each indicator stabilizes and let \(P_\infty\) be the set of primes with limiting indicator one. Every finite subset of \(P_\infty\) has reciprocal mass at most \(2.526\), so the reciprocal series on \(P_\infty\) converges.

Choose a finite \(\mathcal C_1\subset P_\infty\) so that
\(\sum_{p\in P_\infty\setminus\mathcal C_1}1/p<\eta/4\). There exists \(y_j\to\infty\) such that for every prime \(p<y_j\) outside \(\mathcal C_0\) the indicators agree with their limits. Delete prices for \(p<y_j\) outside \(\mathcal C_0\cup\mathcal C_1\). Decreasing the target penalty can only improve the upper bound for the original difference in terms of the modified one. The source loss is at most
\[
 M_j\sum_{p\in P_\infty\setminus\mathcal C_1}\frac{1}{p-1}
 \le 2M_j\sum_{p\in P_\infty\setminus\mathcal C_1}\frac1p
 <\eta M_j/2.
\]
Apply the fixed-core comparison to the modified prices with core \(\mathcal C_0\cup\mathcal C_1\) and cutoff \(y_j\). The resulting difference is \(o(M_j)\), a contradiction.

More generally a sufficient condition for a sequence of price vectors is
\[
 \lim_{R\to\infty}\limsup_{j\to\infty}
 \sum_{\substack{p>R\\0<w_{j,p}<1/2}}\frac{w_{j,p}}p=0.
 \tag{3}
\]
For fixed \(R\) delete prices below \(1/2\) on \(p>R\). The change in the canonical mean is at most \(1+1/R\) times the discarded weighted mass. Apply the theorem with the remaining prices and the fixed set of primes up to \(R\), then let \(R\) tend to infinity. In particular, if at fixed positive density there exists a sequence with \(\tau(A_j,I_j)\ge(2+\delta)n_j\), then its optimal prices in \([0,1]\) satisfy, for every fixed \(R\),
\[
 (1+1/R)\sum_{\substack{p>R\\0<w_{j,p}<1/2}}\frac{w_{j,p}}p
 \ \ge\ \delta\frac{n_j}{M_j}-o_R(1).
 \tag{4}
\]
For (4) apply coefficient two to the modified vector and bound the loss in dual value by the canonical loss. Rounding an optimal vertex adds \(o(M_j)\) by the prime-counting bound.
