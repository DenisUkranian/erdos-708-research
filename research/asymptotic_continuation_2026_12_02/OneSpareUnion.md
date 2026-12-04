# One large spare for a singleton crossing

Let \(H\to\infty\) and \(Y=Y(H)\to\infty\). Let \(\mathcal L\) be any set of primes in \((Y,\sqrt H]\), let \(\mathcal Q\) be any set of primes in \((\sqrt H,H]\), and let \(I\) be any interval of length \(H\). Uniformly in the sets and the shift,
\[
\#\{a\le H:\exists\,q\in\mathcal Q,\ \ell\in\mathcal L,\ q\ell\mid a\}
 \ \le\
\#\{b\in I:\exists\,\ell\in\mathcal L,\ \ell\mid b\}+o(H).
\tag{1}
\]
The left-hand interval is positive. This gives the unconditioned binary one-spare comparison when a single light prime is enough for the crossing. It leaves exact rough profiles and crossings that require several light factors untreated.

Write \(a(R)=\sum_{\ell\in\mathcal L,\ \ell\le H^R}1/\ell\) for \(0\le R\le1/2\), \(\lambda=a(1/2)\), and \(s=a(1/4)\).

## Canonical bound

A source row contains at most one \(q>\sqrt H\). For such a \(q\), divide its multiples by \(q\) to obtain a canonical interval of length \(H/q=H^R\), where \(R=1-\log q/\log H\). Use all light primes \(\ell\le H^R\) with the union bound, except that for a subset of primes \(\ell\le H^{R/2}\) with reciprocal mass approaching \(\min(1,a(R/2))\), apply the three-term upper Bonferroni bound. Every pair of these smaller primes has product at most \(H^R\). Its counting error summed over pairs is \(O(\pi(\sqrt{H^R})^2/H^R)=o(1)\), uniformly whenever the subset is nonempty, since then \(H^R\ge Y^2\). Third moments need only the upper bound by reciprocal products. Diagonal errors are \(O(1/Y)\). The resulting proportion is at most
\[
 \min\big(1,\ a(R)-h(a(R/2))\big)+o(1),
 \qquad h(v)=\tfrac12 \min(v,1)^2-\tfrac16\min(v,1)^3 .
\]
The nonnegative function inside this sum over \(q\) has bounded variation on \(0\le R\le1/2\), uniformly when \(\lambda\) stays bounded. Mertens' theorem on primes \(H^{1/2}\le q\le H\) therefore gives
\[
 S\le \int_0^{1/2}\min(1,\ a(R)-h(a(R/2)))\frac{dR}{1-R}+o(1),
\tag{2}
\]
where \(S\) is the normalized canonical count and all \(q>\sqrt H\) can be used for the upper bound. For bounded variation transfer, compare the integral and the sum by integration by parts with the cumulative reciprocal mass of \(q\), whose difference from the displayed density tends uniformly to zero.

For \(R\le1/4\), apply
\[
 \min(1,\ a(R)-h(a(R/2)))
 \le \min(1,a(R))-
       \big(h(a(R/2))-(s-1)_+\big)_+ .
\]
For \(R>1/4\) the same holds with \(\lambda\) in place of \(s\). In the subtracted integrals put \(R=2u\) and use \(2/(1-2u)\ge2/(1-u)\). For \(\delta\ge0\), \(g_\delta(v)=\min(v,1)-2(h(v)-\delta)_+\) is nonnegative and increasing on \(v\ge0\). Below one its derivative, where defined, is either one or \((1-v)^2\), and above one it is constant. Using \(a(u)\le s\) for \(u\le1/4\) gives
\[
 S\le \log(3/2)\min(\lambda,1)
       +\log(8/7)g_{(s-1)_+}(s)
       +\log(7/6)g_{(\lambda-1)_+}(s)+o(1).
\tag{3}
\]
Upper bounds for the three logarithms are respectively \(0.406,0.134,0.155\), by truncating the alternating series for \(\log(1+x)\) after \(7,3,3\) terms. Their sum \(0.695\) also upper-bounds \(\log 2\).

## Shifted lower bound

For \(r_\ell=1/\ell\), let \(\psi_\ell(y)=(r_\ell-y)/(1-r_\ell)\). In the independent Bernoulli model its mean is zero, squared norm is \(r_\ell/(1-r_\ell)\), and its value at \(y=0\) equals that squared norm. The products \(\psi_D=\prod_{\ell\in D}\psi_\ell\) are orthogonal.

Fix \(\eta>0\) small and sum \(\psi_D\) over the family consisting of the empty set, all singleton primes in \(\mathcal L\) at most \(H^{1/2-\eta}\), all pairs with both primes at most \(H^{1/4-\eta}\), and all triples with all primes at most \(H^{1/6-\eta}\). Call the polynomial \(Z\) and write \(F=\sum_D\prod_{\ell\in D}(\ell-1)^{-1}\). On a target row of no light divisors, \(Z=F\), so its indicator is bounded by \((Z/F)^2\). The mean of \(Z^2\) on the shifted interval is \(F+o(1)\). Indeed each product of two indexed moduli is at most \(H^{1-2\eta}\), there are at most \(H^{1/2-\eta}\) distinct indexed moduli, and each \(\psi_D\) has uniformly bounded coefficient sum since its degree is at most three. Expanding the square and counting congruences gives an absolute error \(O(H^{-2\eta})\).

Send \(H\to\infty\) and then \(\eta\downarrow0\). Mertens controls the cutoff errors, and distinctness errors are \(o(1)\) for bounded \(\lambda\). The reciprocal mass below \(H^{1/6}\) is at least \((s-\log(3/2))_+-o(1)\). Thus the normalized shifted hit count \(T\) satisfies
\[
 T\ge 1-\frac1{1+\lambda+s^2/2+(s-0.406)_+^3/6}-o(1).
\tag{4}
\]

## Scalar comparison

For bounded \(\lambda\), the [analytic scalar comparison](../article_2026_12_04/one-spare.md) shows that the lower function in (4) exceeds the upper function in (3) by at least \(\min(\lambda,1)/200\). The proof reduces the inequality to the endpoints of concave quadratic pieces and compares them by elementary inequalities.

For \(\lambda\ge7/3\), choose a subset of light reciprocal mass \(7/3+o(1)\), possible since each term is at most \(1/Y\). The first and second moments and Cauchy--Schwarz give a shifted hit density at least \(7/10-o(1)\). The canonical density is at most \(\log 2+o(1)<139/200+o(1)\) by counting possible spares. This gives the same surplus when \(\lambda\ge7/3\), and proves (1) in all cases.

## Connection to the cubic residual

The earlier cubically large heavy prime in the quotient at a later heavy root lies above the square root. If the crossing needs only one qualifying light divisor and no profile conditioning, (1) compares that source loss to one available shifted light-hit count. Integrating the binary inequality in the threshold also handles monotone maxima of individual qualifying light prices. The full cubic residual depends on multi-light threshold crossings and the target budget already charged for other source rows. Formula (1) leaves these terms open.
