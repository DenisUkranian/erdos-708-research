# Light and unit prices with an arbitrary growing core

**Theorem.** Suppose \(\log y=o(\log M)\). The prices \(w_p\in[0,1]\) of primes up to \(y\) are arbitrary. On primes \(p>y\) allow any mixture of prices in
\[
 w_p\in[0,1/2]\cup\{1\}.
\]
More generally, for \(0<\beta\le1/2\) the exterior prices may lie in
\[
 \{0\}\cup[\beta,1/2]\cup[1-\beta/400,1].
\]
Then for \(X(v)=\sum_{p\le M}w_pv_p(v)\), every interval \(I\) of \(M\) consecutive positive integers and every \(t_0\ge0\),
\[
 \sum_{v\le M}(t_0+X(v)-2)_+
 \ \le\
 \sum_{v\in I}(t_0+X(v)-1)_+ + o(M)
\tag{1}
\]
uniformly over prices, \(t_0\) and shifts. With unit heavy prices the light prices may reach \(1/2\). The core may contain all primes up to \(\exp((\log M)^\theta)\) for any fixed \(\theta<1\).

We use the [filtered reciprocal moments and small profiles](MixedCoreCap_RU.md) and the [global budget lemma](UnitMixedBudget_RU.md). We derive the local budget and its rational certificate in the presence of a core.

## 1. Removing the core

Increase \(y\) to \(\max(y,\log M)\) and replace exterior valuations by indicators of distinct prime divisors. The source loses \(o(M)\), while on the target this replacement decreases the hinge. Let \(T\) be the core price including \(t_0\), \(W\) the exterior load, \(m=\sum_{p>y}w_p/p\) and \(u=3-\sqrt3\). For \(m\ge u\) the usual canonical cap \(\min(W,2)\) has mean \(\ge1-o(1)\), as proved in [RootedMixedFull_RU.md](RootedMixedFull_RU.md). Adding the core only increases the cap. Counting multiples shows that the full linear target sum dominates its canonical counterpart. Henceforth assume \(m<u\).

Extract the common term \((T-1)_+=T-\min(T,1)\). The linear target sum of \(T\) dominates its source counterpart, and the bounded term transfers by the profile law. The remaining thresholds are \(1+d,d\), where \(d=1-\min(T,1)\). Discretize \(d\) on a grid of mesh \(1/J\). Replacing \(d\) by its grid value changes the two hinge sums by at most \(2M/J\) in total. Let \(b\) be the indicator of a small-profile cell and \(d\) its grid value. Write \(\mu_b\) for the model mean of \(b\). All estimates below carry the common weight \(b\). Finally sum over cells and take \(J\to\infty\).

## 2. Profiles with a small threshold or large mass

For \(d=0\) the exterior target hinge equals \(W\), which dominates the source hinge pointwise. The linear observable \(bW\) transfers by counting multiples with the small-profile filter.

For \(0<d\le1/2\) write
\[
 u_p=\min(w_p/d,1),\qquad
 Z=\sum_{p>y}u_p\mathbf1_{p\mid v},\qquad
 R=\sum_{p>y}(w_p-d)_+\mathbf1_{p\mid v}.
\]
Since \(W=dZ+R\) and \(R>0\) implies \(Z\ge1\), the target hinge equals \(R+d(Z-1)_+\). The source hinge is at most
\[
 R+d(Z-1-1/d)_+\le R+d(Z-3)_+ .
\]
The linear term \(bR\) transfers. Apply the [two-spare-prime argument](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) to the normalized prices \(u_p\le1\) and thresholds 3 and 1. Its version with filter \(b\) follows the proof of [filtered transfer with maximum price \(1/2\)](MixedPairCredit_RU.md). Removing two predecessors now costs at most two units; the remaining counts are the same. Specifically, choose an auxiliary cutoff \(Y=M^{1/j}\ge y\), include all labels \(p\le Y\) in the enlarged profile, view \(b\) as a function of that profile and retain it when comparing rough classes. The common term from the enlarged core is a linear sum minus a bounded cap. The linear sum times \(b\) transfers by the first moments \(\sum u_p/p\le Jm\). Bounded functions of the enlarged profile transfer by the same law for \(Y\) used in the two-spare-prime proof. For fixed \(j\) the unweighted exterior reciprocal mass is at most \(\log j+o(1)\). Take \(M\to\infty\), then \(j\to\infty\).

Now suppose \(1/2<d\le1\). For \(m\ge d+d^2/2\) apply the [canonical cap at threshold \(1+d\)](MixedCoreCap_RU.md). Its weighted mean is \(\ge\mu_b d-o(1)\), while the target cap at \(d\) is at most \(\mu_b d+o(1)\). Otherwise \(m<d+d^2/2\).

Put \(\lambda=\sum_{w_p\in(0,1/2]}(w_p/d)/p\) and \(h=\sum_{w_q>1/2}1/q\) over exterior primes. On light primes \(w_p/d<1\). Write \(\varepsilon=\beta/400\) in the second branch and \(\varepsilon=0\) in the unit-price branch. Then \(m\ge(1-\varepsilon)h+d\lambda\) and the normalized mass \(\sum_{p>y}\min(w_p/d,1)/p\) is at least \((1-\varepsilon)h+\lambda\). If the normalized mass is \(\ge u\), apply the usual cap \(\min(Z,2)\) to the normalized load \(Z\), as in the [growing-core comparison](SubpowerCore_RU.md). The target still equals \(R+d(Z-1)_+\) and the source is at most \(R+d(Z-2)_+\). Moments of degree at most two compare the weighted linear parts and the cap. In the remaining cases put \(U=127/100\) and \(F_0=799/800\). Since \(u/F_0<U\), we have both constraints
\[
 h+\lambda\le U,\qquad F_0h+d\lambda\le d+d^2/2 .
 \tag{2}
\]

## 3. Local budget for \(d>1/2\)

First include all light labels at their original prices \(w_p\le1/2\). Their contributions at thresholds \(1+d,d\) satisfy the filtered two-spare-prime comparison in the appendix of [MixedPairCredit_RU.md](MixedPairCredit_RU.md). Add the heavy labels \(q\) in increasing order. For the estimate give heavy labels temporary weight one and light labels temporary weight \(w_p/d\). For the true previous load \(V\) and \(w=w_q\) the increments are
\[
 \Delta_I=\min(w,(V+w-d)_+),\qquad
 \Delta_J=\min(w,(V+w-1-d)_+).
\]
Subtract \(a_q=(w-d)_+\) on both sides. This term transfers linearly on multiples of \(q\). If \(w\ge d\), then \((\Delta_J-a_q)_+=\min(d,(V-1)_+)\). For \(w<d\) the same right-hand side is an upper bound. Replacing \(V\) by \(K+L\) only increases this bound, where \(K\) counts the heavy predecessors and \(L\) is the original light load. After dividing by \(d\) the source hinge increment is therefore bounded above by
\[
 \binom K2+K(L/d)+\gamma\sum_{\substack{i<j\\\text{present light labels}}}(w_i/d)(w_j/d),
 \qquad \gamma=2d/3.
\tag{3}
\]
The first term suffices for \(K\ge2\), the second for \(K=1\). For \(K=0\) apply the previously established \((L-1)_+\le\frac23\sum w_iw_j\) before dividing by \(d\). On the target retain only the cheap predecessors \(p\le\sqrt H\). Then \((\Delta_I-a_q)/d\) equals \(\min(d,V)/d\) for \(w\ge d\), and equals \((\min(d,V)-(d-w))_+/d\) for \(w<d\), where \(V\) is the actual load of the retained predecessors. Compare with \(\min(1,K+L/d)\) on the same cheap labels. If a heavy label is present, \(\min(d,V)\ge d-\varepsilon\) and \(d-w\le\varepsilon\), so the loss per row is at most \(2\varepsilon/d\le4\varepsilon\). If only light labels occur, the loss is at most \(\varepsilon/d\le2\varepsilon\), and it vanishes on empty rows. In reciprocal mean the loss is thus at most \(\kappa(b_H+c)\) with \(\kappa=1/200\). Indeed \(4\varepsilon\le\kappa\) and \(2\varepsilon\le\kappa w_p/d\) for every light label in the branch with lower bound \(\beta\). Unit prices cause no loss. Now apply the target minorant from the main mixed-price proof.

Let \(H=M/q\). Let \(c,l\) be the temporary weighted masses of light labels up to \(\sqrt H\) and \(H\), respectively, \(z\) the mass of all preceding unit labels, and \(b_H\) the mass of preceding unit labels up to \(\sqrt H\). For \(e\ge0.35/d\) Mertens' estimate gives \(l\le\min(\lambda,c+e)\), and the light mass up to \(H^{1/4}\) is at least \((c-e)_+\) since the temporary weights are at most \(1/(2d)\). As before, treating \(q>M^{1-\eta}\) separately costs \(O(\eta M)+o(M)\). Below, \(h\) denotes the retained heavy mass, which still satisfies (2).

Use the same first two Bonferroni moments on all cheap labels and the third minus fourth moments on the light labels up to \(H^{1/4}\). These give additional slack at least \(A(c-e-9/20)_+\), where \(A=(7/10)^2/2-(7/10)^3/6\). This is the same tangent bound at \(7/10\), now with \(c-e\le U-0.35<1\). All monomials are admissible on the source interval, and their weighted degrees are at most five. Transfer with filter \(b\) using the filtered reciprocal moments, subtract the target lower bound from (3), and cancel the cross terms. The remainder is obtained by multiplying the following function by \(1/q\) and by the common factor \(\mu_b M\), in units of the increment divided by \(d\):
\[
 b_H(z+l-1+\kappa)+c\left(z+\gamma l+\tfrac{1-\gamma}{2}c-1+\kappa\right)-A(c-e-9/20)_+ .
\tag{4}
\]
The light pairs contribute \(\gamma c(l-c/2)\) on the source, and subtracting the target contributes the positive term \(c^2/2\). This gives the coefficient \((1-\gamma)/2\) in (4).

## 4. Eight intervals for the core parameter

As in the [zero-core proof](UnitMixedBudget_RU.md), the ratio \(b_H/z\) and the mass \(c\) are nonincreasing in \(z\). In (4) replace \(l\) by \(\ell(c)=\min(\lambda,c+e)\). Suppose \(d\) lies in one of eight intervals \([a,b_1]\) of length \(1/16\) starting at \(a=1/2\). Use the upper bounds
\[
 e=0.35/a,\qquad
 \gamma=2b_1/3,\qquad
 H_{\max}=\min(U-\lambda,(b_1+b_1^2/2-b_1\lambda)/F_0).
\]
Increasing \(e\) increases \(\ell(c)\) and decreases the slack. Increasing \(\gamma\) increases the budget because \(c(l-c/2)\ge0\). The last bound on \(h\) follows from (2), since \(d+d^2/2-d\lambda\) is increasing for \(d\ge1/2\) and \(\lambda\le U\). In particular \(0\le\lambda\le\lambda_{\max}=\min(U,1+b_1/2)\).

On this outer interval define
\[
 K(c)=c\left(\gamma\ell(c)+\tfrac{1-\gamma}{2}c-1+\kappa\right)
            -A(c-e-9/20)_+ .
\]
The integral of (4) reduces exactly as in the zero-core case. Represent \(b_H/z\) as a mixture of initial intervals \([0,s]\). Convexity in \(c\) between the knots \(0,(\lambda-e)_+,\min(\lambda,e+9/20),\lambda\) allows linear interpolation and nested initial intervals because \(c\) is nonincreasing. Differences between adjacent knots have nonnegative slopes in \(z\) on both sides of \(s\). Thus on each simplex of ordered endpoints the maximum occurs at endpoints \(0,s,h\). This gives a single knot \(c_a\) before \(s\) and a single knot \(c_b\le c_a\) afterwards. By convexity in \(h\) it suffices to take \(h=H_{\max}\), since the left endpoint \(h=s\) is equivalent to the knot \(c_b=0\). The integral becomes
\[
 F=c_b h^2/2+K(c_b)h+(K(c_a)-K(c_b))s
             +(\ell(c_a)-1+\kappa+c_a-c_b)s^2/2+s^3/3 .
\tag{5}
\]

If \(h=0\) the claim is immediate. For \(h>0\) use the cubic Bernstein coefficients of \(F/h\) in \(s/h\), as in the main proof. Split \([0,\lambda_{\max}]\) at \(e,e+9/20,2e+9/20\) and, if \(b_1\ne F_0\), at the switching point of \(H_{\max}\)
\[
 (F_0U-b_1-b_1^2/2)/(F_0-b_1).
\]
Clip any points outside the interval to its endpoints. This partition accounts for all changes in knot order, the slack formula and the formula for \(H_{\max}\). On each cell the cubic coefficients are quadratic polynomials in \(\lambda\). Lean verifies that all their quadratic Bernstein coefficients are nonpositive using the rational endpoints and midpoint of each cell. An independent exact Python check verifies the same signs on nonempty cells. Thus \(F\le0\) holds throughout the admissible range, also after multiplication by \(\mu_b\).

Adding (4) and the discarded large \(q\) gives the desired comparison with error \(O(\eta M)+o(M)\) on cell \(b\). Send \(\eta\) to zero, sum over the finitely many profiles, then send \(J\) to infinity. This proves (1).

FullMixedCore.lean and core_full_certificate.py verify the universal rational budget. UnitMixedBudget.lean and MixedCoreCap.lean verify the underlying Bernstein algebra and local source corrections. The sieve comparisons, profile law and limit arguments are established in the written proof.
