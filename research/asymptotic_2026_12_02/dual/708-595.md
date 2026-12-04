# An explicit bound for every \(n\) with coefficient \(119/20\)

**Theorem.** For every \(n\),
\[
 g(n)\le\left\lfloor\frac{119}{20}n\right\rfloor+\pi(12n).
\]
This proof changes the numerical parameters in John Tripodo's proof for coefficient \(6\). It also bounds weighted sums of divisibility indicators for every \(M\). Earlier work in this project gives the stronger asymptotic estimate \((3+o(1))n\). The present formula has an explicit bound for every size.

**Hinge inequality.** Let \(f_p(j)=\sum_e a_{p,e}\mathbf1_{p^e\mid j}\) for finitely many coefficients satisfying \(a_{p,e}\ge0\) and \(\sum_ea_{p,e}\le1\). Put \(S=\sum_p f_p\), \(c=119/20\) and \(J=[1,M]\cap\mathbb Z\). We prove
\[
 \sum_{j\in J}(S(j)-c)_+\le\sum_{j\in I}(S(j)-1)_+
\]
for every interval \(I\) of length \(M\). We use the carrier construction, the annulus estimate and the disjointness of events in Tripodo's Sections 1–3. We check each step of that proof involving the threshold or numerical parameters. [John Tripodo, Hexagon 2611.01306v1](https://hexagonmath.org/2611.01306v1).

**Large prime powers and large mass.** Remove all activating powers \(p^e>M/2310\). If \(p^e\mid j\le M\), the cofactor \(j/p^e<2310=2\cdot3\cdot5\cdot7\cdot11\) has at most four distinct prime divisors. Thus the source weight on such a \(j\) satisfies \(S(j)\le5<c\) and its initial excess vanishes. On \(I\) the removal can only decrease the right-hand side.

Set \(H=1025/1024\). If the remaining reciprocal mass satisfies \(\sum_{p,e}a_{p,e}/p^e\ge H\), scale the components to mass \(H\) and denote the resulting load by \(V\). Then
\[
 (V-c)_+\le e_7(V_p)+(6-c)e_6(V_p),
\]
where \(e_j\) are the elementary symmetric polynomials. At Boolean vertices this follows from \((k-c)_+\le\binom{k}{7}+(6-c)\binom{k}{6}\) for \(k\) entries equal to one. The right side minus the left side is concave in each coordinate, proving the inequality on the cube. As activating powers are at most \(M/2310\), the sum of \(V\) on \(J\) is at least \((1-1/2310)HM\). For distinct primes, counting multiples of the product of the powers gives \(\sum_J e_j(V_p)\le MH^j/j!\). Hence
\[
 \sum_J\min(S,c)\ge M\big[(1-1/2310)H-H^7/7!-(6-c)H^6/6!\big]>M .
\]
Finally \(\sum_I S\ge\sum_J S\) by counting multiples, so \(\sum_J(S-c)_+\le\sum_I S-M\le\sum_I(S-1)_+\).

**Small mass.** In Tripodo's notation retain the price grid with \(\kappa=16/17\) and replace \(T=6\kappa\) by \(T=c\kappa\). If \(B\) is the sum of the rounded-down components, then \((S-c)_+\le(B-T)_+/\kappa\). As in his construction, after removing the largest full prime power the sum on a hot row still exceeds one because \(T>2\). Let \(\theta\) be the smallest selected carrier price, \(s\) the total carrier price, and \(h\) its number of primes. We have \(1<s\le1+\theta\) and \(2\le h\le1+1/\theta\). Set
\[
 a=(T-1+\theta-s)/\theta,\quad m=\lfloor a\rfloor+1,\quad m_0=\lfloor(T-2)/\theta\rfloor+1.
\]
The monotonicity of \(m_0\) in \(\theta\) used to prove disjointness still holds. All nonnumerical steps of Tripodo's Lemmas 2 and 3 use these formulas with \(T\) as a parameter.

Write \(D_{h,j}=(\prod_{i\le j}p_i)\prod_{j<i\le j+h}(1-1/p_i)\), where \(p_i\) enumerates the primes in increasing order. For the price band with lower endpoint \(b\), we require positivity of
\[
 d=1-2^h/D_{h,m_0}-(1+2^h/D_{h,m_0-1})H/K
\]
and an upper bound \(\gamma_b\) for
\[
 \frac{\min_{2\le r\le m}\varepsilon_r}{\kappa d\,\alpha^h}
 \frac{1-u/K}{s-1+u}(1-\alpha)^{-u/b},\qquad 0\le u<K,
\]
where \(v=\lfloor ra/(r-1)\rfloor\) and
\[
 \varepsilon_r=\theta(v-a)(H/\theta)^r\,\frac{(v-r)!}{v!}
          \left(1+\frac{2^{h-1}}{D_{h,m-r}}\right).
\]
These formulas follow from Tripodo's Lemma 2 and estimates (P) and (B). If \(\sum_b\gamma_b\le1\), summing (P) and applying (B) pointwise gives the desired inequality.

**Finite bands.** Every row of the table has \(\theta\in[b,2b)\). The first row also allows \(\theta=1\). The last column is the numerator of the upper bound \(\gamma_b\) with denominator \(10^9\).

| \(b\) | \(1000K\) | \(1000\alpha\) | \(10^9\gamma_b\) |
|---:|---:|---:|---:|
| \(1/2\) | 2524 | 454 | 690635058 |
| \(1/4\) | 1742 | 508 | 238780075 |
| \(1/8\) | 1333 | 401 | 52726926 |
| \(1/16\) | 1161 | 360 | 11233202 |
| \(1/32\) | 1080 | 347 | 1850159 |

The script verify_708_h595.py checks this with integer and rational arithmetic. For \(\theta=j/D\) with \(16\le j\le31\) and \(D=16/b\) the carrier prices are multiples of \(1/D\). The first band represents one as \(32/32\). For each possible \(s=(n+j)/D>1\) and \(n\le D\) a dynamic program computes the longest decomposition of \(n\) as a sum of allowed price numerators of at least \(j\). Adding one bounds \(h\) from above. All factors of the estimate are monotone in \(h\). For each \(r\) evaluate the fraction \(\varepsilon_r\) above. Partition the continuous variable \(u\) into intervals of length \(\Delta=b/256\). Binary search gives a rational lower bound \(r_0\) for \((1-\alpha)^{1/256}\). On interval \(i\) evaluate \((1-u/K)/(s-1+u)\) at the left endpoint and bound the exponential factor above by \(r_0^{-i-1}\). A rational majorant follows from the recurrence \(t_0=10^{13}\) and \(t_{i+1}=\lceil t_i/r_0\rceil\), which gives \(t_{i+1}/10^{13}\ge r_0^{-i-1}\). This checks all 1,581 combinations of terminal price and attainable mass at the maximal rank.

**Infinite tail.** For \(\theta<1/32\) retain the original \(K=9/8,\ \alpha=2/5,\ \lambda=10\) and the three bands for each dyadic denominator. Since \(T-2>7/2\) the integer \(j_0=\lfloor(T-2)/\theta\rfloor\) satisfies \(j_0\ge58,\ j_0\ge3(h-1)\), in particular \(j_0\ge h+8\). The error estimates in (P) of Appendix A.2 still hold. In the exponential estimate with base \(7/2\) the original lower bound \(6\kappa-2\le\theta a\) is reduced by \((6-c)\kappa=4/85\). Consequently the two majorants of Appendix A.2 acquire a factor \(((7/2)^{4/85})^{1/\theta}\). Since \((7/2)^4<(17/16)^{85}\), put
\[
 Z=\left(\frac9{13}\frac{17}{16}\right)^{32},\qquad
 V=\left(\frac{25}{52}\frac{17}{16}\right)^{32}.
\]
Both functions \(y\mapsto a^y,\ y\mapsto y a^y\) for the respective bases \(a\) decrease on \(y\ge32\). Summing the same geometric series over the remaining bands gives
\[
 3\left[\frac{125}{8}\frac Z{1-Z}
       +\frac{34875}{128}\frac{32V}{1-2V}\right]
 <\frac{2542}{10^6}.
\]
Adding this bound and the five rational bounds in the table gives less than \(997768/10^6<1\), proving the inequality for \(S\).

**Passage to covers.** For ordinary prices \(0\le z_p\le1\) the difference between \(W=\sum z_pv_p\) and \(S=\sum\min(z_pv_p,1)\) is a nonnegative combination of divisibility indicators for prime powers. On its support \(S\ge1\). Thus the inequality passes from \(S\) to \(W\) by Tripodo's Section 4. For those source integers \(F\subseteq A\) whose prime factors are all at most \(12n\), the covering dual has maximum at most \(c|F|\). Rounding a vertex upwards adds at most \(\pi(12n)\) positions. For each of the remaining \(r=n-|F|\) rows assign one full power of a prime \(>12n\) to a target position. At most \(r\) positions are needed, with distinct assignments for each fixed prime by nestedness of the sets of multiples. These may overlap the previous positions, which cover only primes \(\le12n\). Each cofactor below \(M/(12n)\) has at least \(12n\) multiples. Assign them fresh positions successively, since the total cost is at most \(c(n-r)+\pi(12n)+2r\le cn+\pi(12n)<12n\), using \(\pi(12n)\le6n\). Reflect negative intervals; intervals containing zero allow \(B=\{0\}\). Integrality of the cost yields the stated floor. \(\square\)
