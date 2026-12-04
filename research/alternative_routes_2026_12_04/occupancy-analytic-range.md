# An analytic occupancy bound through intensity 1.7

The intermediate-intensity step in Chen Zhisui's dense argument is the inequality
$$
 G(P_0+P_1+P_2/3)\ge 1+2^{-12},
 \tag{1}
$$
where \(G\) is the half-budget partition sum and \(P_j\) is the canonical probability of \(j\) marked primes. The following argument proves (1) directly for \(3/2\le\lambda\le17/10\), with no box calculation in this range. For larger intensities through \(2171/1000\), the [occupancy proof chain](occupancy-route.md) uses Chen's original finite certificate. The notation and Selberg application are from [Chen's manuscript, Section 6.2](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex).

## A bound for the canonical singleton probability

In the limiting model, the logarithmic cost spectrum \(\mu\) is dominated by \(du/u\) on \((0,1]\). An atom at zero is allowed. The intensity masses of the lower and upper halves are
$$
 a=\mu([0,1/2]),\qquad b=\mu((1/2,1]),\qquad \lambda=a+b.
$$
The partition sum \(G\) starts with \(1+a\). Its second-degree term is one half of the product mass of ordered cost pairs with sum at most \(1/2\). Let
$$
 t=\sqrt{2(G-1-a)}.
$$
Every pair of costs at most \(1/4\) fits the half budget. Consequently,
$$
 \mu([0,1/4])\le t,\qquad
 G\ge1+a+\tfrac12(a-\log 2)_+^2.
 \tag{2}
$$
The second inequality uses \(\mu((1/4,1/2])\le\log 2\).

At most one canonical marked hit can have cost \(u>1/2\). The intensity measure of this distinguished hit is \(\mu\) restricted to \((1/2,1]\). Given that hit, the expected number of other marked hits is \(\mu([0,1-u])\), by the canonical second factorial moment with budget one. Thus the conditional singleton probability is at least \((1-a)_+\), by the bound of an event indicator by its count. If \(u\ge3/4\), it is also at least \((1-t)_+\), by (2). The portion of upper-half intensity with \(u<3/4\) is at most \(\log(3/2)\). We use the rational upper bounds
$$
 q=7/10>\log 2,\qquad k=41/100>\log(3/2).
$$
The positive Taylor sums through degree four for \(e^q\) and degree three for \(e^k\) prove these strict bounds. It follows for \(b\ge k\) that
$$
 P_1\ge k(1-a)_++(b-k)(1-t)_+.
 \tag{3}
$$
If \((1-t)_+\le(1-a)_+\), use the basic lower bound for every upper-half hit. Otherwise at least \(b-k\) units of upper-half intensity receive the larger lower bound, giving (3).

Writing \(K\) for the canonical count of marked hits, the identity
$$
 P_0+P_1+P_2/3
 =1-\lambda/3+\bigl(P_1+\mathbb E(K-3)_+\bigr)/3
 \tag{4}
$$
follows by checking the integer values of \(K\) and using \(\mathbb E K=\lambda\). In particular, it suffices to establish the claimed product bound with the nonnegative overflow term dropped.

## Rational bounds on the three ranges

Throughout \(3/2\le\lambda\le17/10\), the baseline \(1-\lambda/3\) is at least \(13/30\).

**If \(a\ge5/4\).** Equation (2) gives
$$
 G(1-\lambda/3)\ge
 \left(1+\tfrac54+\tfrac12(\tfrac54-\tfrac7{10})^2\right)\tfrac{13}{30}
 =\tfrac{24973}{24000}.
$$

**If \(a\le5/4\) and \(b\le k\).** Then \(a\ge109/100\), since \(\lambda\ge3/2\). The function \((1+a)(259/100-a)/3\) is concave. Its endpoint values on \([109/100,5/4]\) are \(209/200\) and \(201/200\). Since \(G\ge1+a\) and \(3-\lambda\ge259/100-a\), the baseline product is at least \(201/200\).

**If \(a\le5/4\) and \(b\ge k\).** Put
$$
 B=1-(a+b)/3+k(1-a)_+/3,\qquad C=(b-k)/3.
$$
Here \(B>0\) and \(C\ge0\). Equations (3) and (4) lower-bound the product in (1) by \((1+a+t^2/2)(B+C(1-t)_+)\). Using \((1-t)_+\ge1-t\) in the constant part and retaining just \(Bt^2/2\) in the quadratic part gives
$$
 (1+a+t^2/2)(B+C(1-t)_+)
 \ge (1+a)(B+C)-(1+a)Ct+Bt^2/2
 \ge (1+a)(B+C)-\frac{((1+a)C)^2}{2B}.
 \tag{5}
$$
For fixed \(a\), \(B+C\) is independent of \(b\). As \(b\) increases, \(C\) increases and \(B\) decreases. Thus the last bound only decreases when \(b\) is replaced by its upper bound \(\min(7/10,17/10-a)\).

When \(a\le1\), use \(b=7/10\) in (5). Then \(a\ge4/5\), \(B\ge13/30\), \(C=29/300\), and \(B+C=1-47a/100\). The concave expression \((1+a)(1-47a/100)\) is at least \(53/50\) on \([4/5,1]\). Therefore (5) is at least
$$
 \tfrac{53}{50}-\frac{(2\cdot29/300)^2}{2\cdot13/30}
 =\tfrac{19829}{19500}.
$$
When \(1\le a\le5/4\), use \(b=17/10-a\). Then \(B=13/30\), \(C=(129/100-a)/3\), and \(R=(1+a)C\) is decreasing and positive. The expression in (5) is concave. Its first term \((1+a)(B+C)\) is concave quadratic. For its second term, \(0<R\le97/500\), \(|R'|\ge57/100\) and \(R''=-2/3\), so
$$
 (R^2)''=2\bigl((R')^2+RR''\bigr)
 \ge 2\left((57/100)^2-\tfrac{97}{500}\tfrac23\right)>0.
$$
The endpoint values of (5) are \(19829/19500\) and \(26103/26000\). Both exceed \(1+2^{-12}\). The other cases give larger lower bounds, proving (1) on the claimed interval.

Combining (1) with the Selberg upper bound \(G^{-1}+o(1)\) on the shifted empty-event probability gives Chen's desired occupancy comparison in this interval. Every argument above uses only canonical first and second factorial moments and the finite half-budget pair term in \(G\). The valuation matching and the final row allocation retain the original proof and attribution.

[Lean checks the rational endpoint comparisons](OccupancyEndpoints.lean). The spectral estimates and concavity argument are the written steps above.
