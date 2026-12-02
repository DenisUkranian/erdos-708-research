# A finite hinge certificate for rank cutoffs

Let \(P\) be a finite label set. Write \(W(B)=\sum_{i\in B}w_i\), with \(0\le w_i\le1\). A monomial \(y_D=\prod_{i\in D}y_i\) is admissible when \(D\) is an allowed mask. The following construction gives a simultaneous minorant for rank cutoffs and for a band with an incompatible class of exceptional labels.

## 1. A bounded-loss polynomial for a rank cutoff

Let \(f:2^P\to\mathbb R\) be inclusion-monotone, with \(f(\varnothing)=0\). For \(S\ne\varnothing\) set
\[
 c_f(S)=\frac1{|S|}\sum_{i\in S}\bigl(f(S)-f(S\setminus\{i\})\bigr).
\]
The coefficients \(c_f(S)\) are nonnegative. For every \(B\), putting \(N=|B|\), a uniform random permutation of \(B\) gives
\[
 f(B)=\sum_{k=1}^{N}\sum_{\substack{S\subseteq B\\|S|=k}}
                  \frac{c_f(S)}{\binom Nk}.                           \tag{1}
\]
Its prefix of size \(k\) is a uniform \(k\)-subset and, conditionally on that set, the last member is uniform within it. The differences along prefixes telescope before taking expectations.

**Theorem 1.** For each integer \(r\ge0\) there is a multilinear polynomial \(G_{f,r}\) of degree at most \(r\), with zero constant term, such that \(G_{f,r}(B)\le f(B)\) on every mask. On \(0<|B|\le r\) one has
\[
 0\le f(B)-G_{f,r}(B)=
 \begin{cases}
    \dfrac{|B|}{r}\,c_f(B),& r-|B|\text{ even},\\
    0,& r-|B|\text{ odd}.
 \end{cases}                                                         \tag{2}
\]
In particular \(G_{f,r}(B)\ge0\) on those masks. For \(r=0\) the zero polynomial suffices.

Fix \(1\le k\le r\) and write
\[
 \phi_k(t)=\frac{k!}{t(t-1)\cdots(t-k+1)} \qquad(t\ge k).
\]
Every derivative of order \(j\) has sign \((-1)^j\), by the Leibniz rule on the reciprocal factors. Thus every divided difference of order \(j\) at distinct real nodes \(\ge k\) has sign \((-1)^j\), by applying Rolle's theorem \(j\) times to the difference between the function and its interpolation polynomial through the \(j+1\) nodes.

If \(r-k\) is odd, let \(\psi_{k,r}\) interpolate \(\phi_k\) at the even number of consecutive integer nodes \(k,\ldots,r\). If \(r-k\) is even and positive, instead use the even number of nodes \(k+1,\ldots,r\). If \(k=r\), use \(\psi_{k,r}=0\). The degree is at most \(r-k\). At any integer \(N\ge k\) not a node the interpolation remainder is a divided difference of even order times a product in which consecutive nodes can be paired. Every factor pair \((N-j)(N-j-1)\) is nonnegative. Consequently \(\psi_{k,r}(N)\le\phi_k(N)\).

For odd \(r-k\) equality holds throughout \(k\le N\le r\). For even \(r-k\) equality holds there except possibly at \(N=k\). Write \(d=r-k\). The beta integral representation
\[
 \phi_k(k+n)= k\int_0^1 t^n(1-t)^{k-1}\,dt
 \qquad (n\ge0\ \text{integer})
\]
follows by integrating by parts, and gives \(\Delta^d\phi_k(k)=(-1)^d k/(k+d)\) by expanding the difference inside the integral. At \(N=k\) the nodes together with \(N\) are consecutive. The divided difference is the finite difference divided by \(d!\); the product of node differences has absolute value \(d!\). For even \(d>0\),
\[
 \phi_k(k)-\psi_{k,r}(k)=k/r .
\]
The same identity for \(d=0\) follows from \(\psi_{r,r}=0\).

Define
\[
 G_{f,r}(B)=\sum_{\substack{\varnothing\ne S\subseteq B\\|S|\le r}}
      c_f(S)\,\psi_{|S|,r}(|B|).
\]
The corresponding summand is \(c_f(S)y_S\psi_{|S|,r}(\sum_i y_i)\), of degree at most \(r\). Multilinearizing preserves its Boolean values and cannot increase degree. Since \(c_f(S)\ge0\), (1) and the bound on \(\psi\) give the upper bound on all masks, including masks of size greater than \(r\). For \(N\le r\), the only potentially altered term in (1) is \(S=B\), at \(k=N\). This proves (2). Nonnegativity follows from \(c_f(B)\le f(B)\).

## 2. Arbitrary prices on a pure rank cutoff, or one arbitrary exception

**Corollary 2.** If the allowed masks are exactly those with at most \(r\) labels, for any \(d\ge0\) and all weights \(w_i\in[0,1]\) there is a polynomial of degree at most \(r\) satisfying
\[
 G(B)\le (W(B)-d)_+\quad\text{on all masks},\qquad
 G(B)\ge (W(B)-d-1)_+\quad\text{on allowed masks}.
\]
Use \(f(B)=(W(B)-d)_+\). Every last increment is at most \(w_i\le1\), by the one-Lipschitz property of the hinge. Combine (2) and nonnegativity. For costs given by logarithmic prime sizes, \(\alpha>1/(r+1)\), \(\beta\le1/r\) suffice for a band \(M^\alpha\le p\le M^\beta\).

**Corollary 3.** Let \(P=C\sqcup H\), and suppose the allowed masks are:

- Any subset of \(C\) of size at most \(r\).
- A single \(h\in H\) together with any subset of \(C\) of size at most \(r_h\).

Here \(0\le r_h\le r\) may depend on \(h\), and no allowed mask contains two labels from \(H\). Then the same two hinge bounds hold by one polynomial supported on allowed monomials, for arbitrary prices on both \(C\) and \(H\).

For \(D\subseteq C\), let \(f_0(D)=(W(D)-d)_+\) and
\[
 f_h(D)=(W(D)+w_h-d)_+-(W(D)-d)_+.
\]
Both functions are inclusion-monotone. For \(f_h\) this is because a fixed increment of a convex hinge is nondecreasing in its initial argument. Put \(b_h=f_h(\varnothing)\) and apply the rank polynomial to \(f_h-b_h\). Use
\[
 G(B)=G_{f_0,r}(B\cap C)+
       \sum_{h\in B\cap H}\bigl(b_h+G_{f_h-b_h,r_h}(B\cap C)\bigr).
\]
Every monomial is allowed, since the term in the sum includes the factor \(y_h\). For any target mask, monotonicity of the marginal increments of the hinge shows
\[
 (W(B)-d)_+\ge f_0(B\cap C)+\sum_{h\in B\cap H} f_h(B\cap C)\ge G(B).
\]
On an allowed source mask with sole exception \(h\), set \(D=B\cap C\). If \(D=\varnothing\), \(G(B)=b_h=(W(B)-d)_+\). Otherwise both polynomial contributions are nonnegative and their losses total at most
\[
 c_{f_0}(D)+c_{f_h}(D)=c_{f_0+f_h}(D)\le1 .
\]
The equality is linearity of the last-increment functional. The inequality follows from the one-Lipschitz bound for the hinge with background \(w_h\). This pays the source hinge once. The case without exception is Corollary 2. An arithmetic geometry example is a narrow band in \(C\), with each \(h>\sqrt M\) avoiding a split inside any fixed cheap rank for the product budget \(M/h\).

## 3. Two exceptions with enough residual ranks

In Corollary 3, now allow arbitrary masks with up to two exceptions, subject to the following assumptions. The allowed masks form a downward-closed family, and the empty-exception and one-exception subfamilies are precisely the indicated rank cutoffs. Whenever an exceptional label \(h\) can occur with another exceptional label, assume \(r_h\ge2\). Assume \(r\ge2\). Then the same polynomial \(G\) compares the two hinges for \(d=1\), regardless of which masks with two exceptions are allowed.

The target bound from Corollary 3 is unchanged. Let an allowed source mask \(B\) have exceptions \(h,j\). Put \(D=B\cap C\), \(W=W(D)\), and \(H=w_h+w_j\). If \(D=\varnothing\) the source excess vanishes. For every \(c\in D\), define \(\Delta_c f=f(D)-f(D\setminus\{c\})\). By (2) the combined loss relative to \(f_0+f_h+f_j\) is bounded by
\[
 \ell\le \frac1r\sum_c\Delta_c f_0+
           \frac1{r_h}\sum_c\Delta_c f_h+
           \frac1{r_j}\sum_c\Delta_c f_j .
\]

Suppose \(W<1\) and the source excess is positive. Write \(b=1-W\). Then \(H>1+b\) and each exceptional price exceeds \(b\), because each is at most one. We have \(f_0=0\) and \(f_i=w_i-b\) for \(i=h,j\). Hence the source excess \(H-b-1\) is less than or equal to \(f_h+f_j-W\). The last increments of either \(f_h\) or \(f_j\) are at most \(w_c\); thus \(\ell\le W(1/r_h+1/r_j)\le W\), as required. If the source excess vanishes, nonnegativity on the allowed mask suffices.

Suppose \(W\ge1\). Then \(f_0+f_h+f_j=W+H-1\), so a combined loss of at most one suffices. Put \(e_c=(w_c-(W-1))_+\). We have \(\Delta_c f_0=w_c-e_c\) and \(\Delta_c f_i=\min(w_i,e_c)\le e_c\) for \(i=h,j\). If \(W\ge2\), all \(e_c=0\), and \(\ell\le W/r\le1\). If \(1\le W\le2\), \(\sum_c e_c\le2-W\): with at most one positive term this follows from \(w_c\le1\), and with at least two it follows by subtracting at least \(2(W-1)\) from their total prices, which are at most \(W\). Since \(r_h,r_j\le r\), the coefficient of this sum below is nonnegative. Consequently
\[
 \ell\le \frac{W}{r}
       +\left(\frac1{r_h}+\frac1{r_j}-\frac1r\right)(2-W)
 \le \max\left(\frac2r,\frac1{r_h}+\frac1{r_j}\right)\le1.
\]
This covers every allowed mask.

The \(d=1\) comparison for this same geometry also implies the versions with \(0\le d\le1\), possibly using a different polynomial. For \(d=0\) the linear polynomial \(W\) suffices. For \(0<d\le1\) set \(z_i=\min(w_i/d,1)\), \(R(B)=\sum_{i\in B}(w_i-d)_+\). Then \((W-d)_+=R+d(Z-1)_+\) for \(Z=\sum z_i\), and \((W-d-1)_+\le R+d(Z-2)_+\). Apply the \(d=1\) result to \(Z\), multiply its certificate by \(d\), and add \(R\).

## 4. Uniform transfer to actual intervals

Fix \(c>0\). Let all active primes exceed \(M^c\), and assume that the admissibility rule \(\prod_{p\in D}p\le M\) for their subsets has one of the preceding geometries. Put \(Y(v)=\sum_p w_p1_{p\mid v}\). The certificate transfers between \(J=[1,M]\) and every positive interval \(I\) of \(M\) integers:
\[
 \sum_{v\in J}(Y(v)-d-1)_+
 \le \sum_{v\in I}(Y(v)-d)_+ + O_{c}(M/\log M)
\]
for the \(d\)-ranges of the corresponding results. Indeed each monomial \(y_D\) counts multiples of \(\prod_{p\in D}p\). Its count on either window differs from \(M/\prod_{p\in D}p\) by at most one. Its coefficient has magnitude at most \(3^{|D|}\), as proved below. To sum weighted monomials, mark the largest prime and let \(u\) be the product of the other primes. If a marked prime exists, \(M/u\ge M^c\), so Chebyshev's bound provides \(O_c(M/(u\log M))\) choices. The reciprocal sum for \(u\), with weight \(3^{|D|-1}\), is at most \(\prod_{M^c<p\le M}(1+3/p)=O_c(1)\) by Mertens' theorem. Hence the total coefficient norm is \(O_c(M/\log M)\), and the pointwise hinge bounds complete the estimate. At \(d=1\) the full valuations in the original \(X\) can be restored because they only increase the target hinge and their canonical excess over \(Y\) has sum at most \(M\sum_{p>M^c}1/[p(p-1)]=o(M)\). Thus, for any chosen \(A\), an optimal dual price vector in this class proves \(\tau(A,I)\le2|A|+o(M)\) by the ordinary covering LP vertex rounding.

## 5. Norm and scope

On every admissible mask \(D\) and every \(E\subseteq D\), these hinge polynomials satisfy \(0\le G(E)\le |E|\). By Boolean Möbius inversion the coefficient of an admissible degree-\(k\) monomial has absolute value at most \(\sum_{E\subseteq D}|E|=k\,2^{k-1}\le 3^k\). Thus two nonnegative finite measures with matching allowed inclusion moments and first measure supported on allowed masks satisfy the corresponding hinge inequality.

The proof requires an exact rank cutoff in each indicated complex. If some subsets of a given rank are incompatible and others compatible, the polynomial after multilinearization need not have admissible support. Simply summing marginal increments from the same baseline need not pay a source's joint increment for three or more exceptions. The paired interpolation and permutation argument is written above. The Python script replays finite examples with exact rationals. The Lean file checks the consecutive-pair sign, the local simultaneous loss inequality, and the scalar bounds used for two exceptions. The interval transfer and the interpolation proof are written arguments.
