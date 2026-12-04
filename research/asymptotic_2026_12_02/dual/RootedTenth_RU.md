# Mixed prices on primes from \(M^{1/10}\)

**Theorem.** Let \(P\subseteq[M^{1/10},M]\) be any set of primes, let \(w_p\in[1/2,1]\) and \(X(v)=\sum_{p\in P}w_pv_p(v)\), and let \(I\) be any interval of \(M\) consecutive positive integers. Uniformly in \(P,w,I\),
\[
 \sum_{m=1}^M(X(m)-2)_+\le\sum_{v\in I}(X(v)-1)_++o(M).
\tag{1}
\]
This proves the mixed-price comparison in the indicated range without a small-prime core. The previous threshold for these mixed prices was \(M^{1/6}\). For problem 708, (1) excludes these price vectors as witnesses to failure of coefficient two when \(|A|\asymp M\). Arbitrary supports and prices below \(1/2\) remain open here.

## Multiples of a fixed label

Let \(H\to\infty\), let \(J_H\) be any half-open real window of length \(H\), and let \(R\) be a set of primes \(\ge H^{1/9}\). Let \(N(v)\) count distinct divisors of \(v\) belonging to \(R\). Then
\[
 \frac{\#\{v\in J_H\cap\mathbf Z:N(v)>0\}}{H}
 \ge\frac1H\sum_{1\le a\le H}
 \left(\mathbf1_{N(a)\ge3}+\frac23\mathbf1_{N(a)=2}\right)-o(1).
\tag{2}
\]
Put \(P_0=R\cap[H^{1/9},\sqrt H]\), \(Z(v)=\sum_{p\in P_0}\mathbf1_{p\mid v}\) and \(s=\sum_{p\in P_0}1/p\). Mertens gives \(s\le\log(9/2)+o(1)\). On the source interval \(N(a)\le Z(a)+1\), and the integrand on the right of (2) is at most \(f(Z(a))\), where \(f(0)=0\), \(f(1)=2/3\) and \(f(k)=1\) for \(k\ge2\). For every integer \(k\ge0\),
\[
 3f(k)+\binom k2\le2k+\binom k4 .
\tag{3}
\]
Check \(k\le4\) directly. Passing from \(k\ge4\) to \(k+1\) increases the difference by \(2-k+\binom k3\ge0\).

On both windows the first two factorial moments of \(Z\) are \(s+o(1)\) and \(s^2/2+o(1)\). Every pair modulus is at most \(H\), integer-part errors in the pair moment total at most \(O(\pi(\sqrt H)^2/H)=o(1)\), and the diagonal mass \(\sum_{p\in P_0}p^{-2}\) is \(o(1)\). Put \(A_4=H^{-1}\sum_{a\le H}\binom{Z(a)}4\). By (3) the right-hand side of (2) is at most
\[
 \frac23s-\frac16s^2+\frac13 A_4+o(1).
\tag{4}
\]
When \(s\le24/25\), use Bonferroni's bound \(\Pr_{J_H}(Z>0)\ge s-s^2/2-o(1)\) and the crude multiple count \(A_4\le s^4/24\). The difference of the two bounds is \(s(1-s-s^3/24)/3\ge0\).

## A Selberg square on an arbitrary shift

Suppose \(24/25\le s\le \log(9/2)+o(1)\). Let \(\mathcal D\) be the set of squarefree \(d\le\sqrt H\) with at most three prime factors from \(P_0\), including \(d=1\). Write \(r_p=1/p\), \(Y_p(v)=\mathbf1_{p\mid v}\) and
\[
 L(Y)=\sum_{d\in\mathcal D}\prod_{p\mid d}\frac{r_p-Y_p}{1-r_p},
 \qquad G=\sum_{d\in\mathcal D}\prod_{p\mid d}\frac{r_p}{1-r_p}.
\tag{5}
\]
On a row with \(Y=0\) we have \(L=G\), giving \(\mathbf1_{Z=0}\le L^2/G^2\). In the independent \(Y_p\sim\operatorname{Bernoulli}(r_p)\) model distinct products in (5) are orthogonal. The mean square of each product is \(\prod_{p\mid d}r_p/(1-r_p)\), giving \(\mathbb E L^2=G\) in the model.

For the shift expand the square and use \(Y_p^2=Y_p\). Each moment indexed by \(d,e\) belongs to a squarefree divisor of \(de\) and differs from its model value by at most \(1/H\). At a given \(d\) the sum of absolute coefficients is at most \(3^3\), each prime providing \((1+r_p)/(1-r_p)\le3\). Also \(|\mathcal D|=O(\sqrt H/\log H)\). Indeed, fix the product \(e\) of at most two smaller prime factors of a chosen \(d\). Its largest prime factor has at most \(\pi(\sqrt H/e)=O(\sqrt H/(e\log H))\) choices subject to \(\sqrt H/e\ge H^{1/9}\). Summing \(1/e\) over those products costs \(1+s+s^2/2=O(1)\). Thus the total error is \(O(|\mathcal D|^2/H)=o(1)\) and on every shift
\[
 \Pr_{J_H}(Z=0)\le G^{-1}+o(1).
\tag{6}
\]

## Lower bound for the denominator

Give a prime \(p\) cost \(\log p/\log H\) and mass \(1/p\). Let \(y\) be the mass of costs up to \(1/4\), \(X_i\) the mass up to \(t_i=i/400\), and \(Z_i\) the mass up to \(1/2-t_i\) for \(45\le i\le100\). Put \(X_{44}=0\). Two primes of cost at most \(1/4\) form an admissible pair in (5). A prime in band \(i\), namely \((t_{i-1},t_i]\) (including the lower endpoint \(1/9\) for \(i=45\)), admits partners in \((1/4,1/2-t_i]\). Hence the total pair mass in \(G\) is at least
\[
 \tfrac12 y^2+\sum_{i=45}^{100}(X_i-X_{i-1})(Z_i-y)-o(1).
\tag{7}
\]
Only the vanishing contribution of equal primes has been subtracted in the first term. Indeed, \(1/(p-1)\ge1/p\) contributes to \(G\) at least the mass counted here.

Put \(y_0=s-\log2\), \(x_i=(s-\log(200/i))_+\), \(x_{44}=0\) and \(z_i=s-\log(1/(1-2t_i))\). Mertens gives \(y\ge y_0-o(1)\), \(X_i\ge x_i-o(1)\) and \(Z_i\ge z_i-o(1)\). In (7) first replace \(Z_i-y\) by the lower coefficients \((z_i-y)_+\) up to \(o(1)\). Partial summation then replaces \(X_i\) by \(x_i\) since the coefficients are nonincreasing in \(i\). This gives \(y^2/2+\sum_{i=45}^{100}(x_i-x_{i-1})(z_i-y)_+-o(1)\). The function of \(y\) is nondecreasing for \(y\ge y_0\): off its breakpoints its derivative is at least \(y-x_{100}=y-y_0\). The error from \(y\ge y_0-o(1)\) remains \(o(1)\) by the uniform derivative bound. Evaluation at \(y=y_0\) and another partial summation give the following lower bound for the pair mass:
\[
 \tfrac12(s-\log2)^2+
 \sum_{i=45}^{99}(s-\log(200/i))_+\log\frac{200-i}{199-i}-o(1).
\tag{8}
\]
For triples take primes up to \(H^{1/6}\). Their mass is at least \((s-\log3)_+-o(1)\) and their contribution from distinct triples is at least \((s-\log3)_+^3/6-o(1)\). Adding (8) and the single-prime contribution \(s\) gives the lower bound \(G\).

## Upper bound for the fourth moment

Every quadruple of costs counted in \(A_4\) has sum at most one. Split the costs into bands indexed by \(j=5,\ldots,23\), the first \([1/9,6/48]\) and the rest \((j/48,(j+1)/48]\). A cost in band \(j\) is at least \(j/48\). Hence the index sum of each admissible quadruple is at most 48.

By Mertens the total mass at indices below \(i\) is at most \(\min(s,\log(9i/48))+o(1)\) for \(i=6,\ldots,23\). Put \(c_5=0\), \(c_i=\min(s,\log(9i/48))\) for \(6\le i\le23\), \(c_{24}=s\) and \(b_j=c_{j+1}-c_j\). At fixed total mass \(s\) the index-sum constraint persists under a decrease of any index. Coupling four independent band choices by their cumulative masses and raising the first 18 cumulative masses to their upper bounds thus gives an upper bound. Include the \(o(1)\) errors in the cumulative masses and cap them at \(s\). This changes the mass polynomial by \(o(1)\). Repetitions only enlarge the count. Therefore
\[
 24 A_4\le C(b)+o(1),\qquad
 C(b)=\sum_{i+j+k+l\le48}b_i b_j b_k b_l,
\tag{9}
\]
where all indices lie in \([5,23]\). For a product \(d\) of four primes the source count is at most \(H/d\). For computation write \(U_t=\sum_{i+j=t}b_i b_j\), so \(C(b)=\sum_{t=0}^{38}U_t\sum_{u=0}^{48-t} U_u\). Lean uses an equivalent integer convolution. Scale the masses by \(D=10^6\) and pack them as digits in base \(B=(2D)^4+2\) starting at index \(5\). Taking the fourth power gives the required coefficients without carries since their total sum is at most \((2D)^4\). Reduction modulo \(B^{29}\) selects coefficients with total index at most \(48=4\cdot5+28\), and reducing modulo \(B-1\) sums them.

## Rational certificate

Let \(D=10^6\). In the lower bound \(G\) replace \(\log2\), \(\log3\) and \(\log(200/i)\) by rational upper bounds, and \(\log((200-i)/(199-i))\) by lower bounds, all with denominator \(D\). Call the result \(\underline G(s)\). In (9) replace the logarithms \(\log(9i/48)\) by rational upper bounds with the same denominator, subject to \(\min(s,\cdot)\), obtaining \(\widehat C(s)\). Then (4) bounds the source quantity by \(1-\underline F(s)+o(1)\), where
\[
 \underline F(s)=1-\tfrac23s+\tfrac16s^2-\widehat C(s)/72.
\tag{10}
\]
For \(24/25\le s\le1.506\) the function \(\underline G\) is nondecreasing and \(\underline F\) is nonincreasing. After rational replacement each band mass is nondecreasing in \(s\). All coefficients of \(C\) are nonnegative and the derivative of \(1-2s/3+s^2/6\) is negative for \(s<2\).

For every \(j=960,962,\dots,1504\) the following has been checked:
\[
  \underline G(j/1000)\,\underline F((j+2)/1000)>1001/1000 .
\tag{11}
\]
Bound the logarithms by a finite series. For \(u\ge1\) take \(t=(u-1)/(u+1)\) and
\[
 2\sum_{k=0}^{31}\frac{t^{2k+1}}{2k+1}\le\log u
 \le 2\sum_{k=0}^{31}\frac{t^{2k+1}}{2k+1}+\frac{2t^{65}}{65(1-t^2)}.
\]
The file `RootedTenth.lean` checks all roundings and the 273 strict inequalities in (11) by integer arithmetic. A second computation in Python uses exact rational bounds for the logarithms and integer arithmetic for (11). Since \(\log(9/2)<1.504078\), the grid covers all \(s\) for sufficiently large \(H\). Monotonicity and (11) give \(G^{-1}\le\underline F(s)+o(1)\) uniformly. Now (6) proves (2).

## Transfer to the original problem

First allow only prices \(1/2\) and \(1\) and count distinct prime factors. Let \(N\) count active primes and \(h\) count active primes of price \(1\). Their doubled load is \(N+h\) and
\[
 (N+h-2)_+=(N-2)_++h\mathbf1_{N\ge2},\qquad
 (N+h-4)_+\le (N-4)_++h\mathbf1_{N\ge4}+\tfrac23 h\mathbf1_{N=3}.
\tag{12}
\]
For the first identity distinguish \(N=0,1,\ge2\). For the second, when \(N=3\) it suffices that \((h-1)_+\le2h/3\) for \(h\le3\). The [two-spare-prime method](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) compares the base hinges \((N-4)_+\) and \((N-2)_+\) for indicators of distinct primes. The linear sums of these indicators on the two intervals differ by at most \(\pi(M)=o(M)\), so the cap comparison there gives the required hinge comparison.

For each active label \(q\) of price \(1\) restrict to multiples of \(q\) and divide by \(q\). The quotient window has real length \(H=M/q\) and the remaining labels form \(R=P\setminus\{q\}\). The additional source term \(q\) in (12) requires two other primes, so it contributes only when \(H\ge M^{1/5}\). Since \(q\ge M^{1/10}\) we have \(H\le M^{9/10}\) and each other prime is at least \(M^{1/10}\ge H^{1/9}\). Apply (2) to this window. The error \(o(H)\) is uniform and totals \(o(M)\) by Mertens since \(\sum_{q\in P}1/q=O(1)\).

For arbitrary prices \(w_p\in[1/2,1]\) round each to \(1\) with probability \(2w_p-1\) and otherwise to \(1/2\). With at least two active labels all rounded sums are at least one, so the target hinge is affine in the prices. With at most one it is zero. Thus the target equals its rounded expectation and convexity bounds the source by its rounded expectation. Restoring multiplicities costs the source at most \(M\sum_{p\ge M^{1/10}}1/(p(p-1))=o(M)\) and only increases the target hinge. This proves (1).

In the bounded dual problem \(\Phi(w)=\sum_{a\in A}X(a)-\sum_{b\in I}(X(b)-1)_+\), the inequality \(X(a)-2\le(X(a)-2)_+\) yields \(\Phi(w)\le2|A|+o(M)\) for these price vectors. For the full asymptotic it remains to control the whole maximum and the families with \(|A|=o(M)\).

## Verification

The file `RootedTenth.lean` checks the finite rational certificate including the logarithmic intervals. The file `MixedHalfOverlap.lean` checks (3), (12), the coefficient \(2/3\) and the inequality for small \(s\). The written proof uses Mertens' asymptotic, elementary multiple counts and the earlier homogeneous comparison. These Lean checks cover the stated finite parts of (1).
