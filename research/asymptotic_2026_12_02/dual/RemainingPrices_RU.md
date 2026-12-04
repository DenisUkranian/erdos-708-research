# Mixed prices required for a possible excess above coefficient two

Fix a sequence \(M\to\infty\) and a cutoff \(y\to\infty\) with \(\log y=o(\log M)\). Take arbitrary dual prices \(w=(w_p)\) in \([0,1]\). Write
\[
 B_-(w)=\sum_{\substack{p>y\\0<w_p<1/2}}\frac{\min(w_p,1/2-w_p)}p,\qquad
 B_+(w)=\sum_{p>y}\frac{(w_p-1/2)_+}p .
\]
The comparisons with arbitrary small-prime core for exterior prices \(\{0\}\cup[1/2,1]\) and \([0,1/2]\) imply
\[
 \Phi_A(w)\le 2n+M\min\{B_-(w),B_+(w)\}+o(M).
 \tag{1}
\]
The first comparison is proved in [SubpowerCore_RU.md](SubpowerCore_RU.md) and the second in the [two-spare-prime theorem](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md).

Replace exterior valuations by indicators of distinct prime factors. This costs the source at most \(M\sum_{p>y}1/[p(p-1)]=o(M)\) and decreases the target penalty, which suffices for an upper bound on the difference. Write \(X\) for the resulting loads. Both hinges are monotone and 1-Lipschitz. Decreasing an exterior price by \(e_p\) costs at most the canonical linear loss \(Me_p/p\) when bounding the old difference by the new one. Increasing a price by \(e_p\) costs at most the target penalty increase \(e_p(M/p+1)\). For simultaneous changes sum these one-sided Lipschitz bounds. The sum of the \(+1\) errors is at most \(\pi(M)=o(M)\).

In the first branch round each exterior price in \((0,1/2)\) to the nearer endpoint in \(0,1/2\). This gives prices in \(\{0\}\cup[1/2,1]\) at cost at most \(MB_-+o(M)\). The existing theorem's proof applies directly to indicators in place of exterior valuations. In the second branch clip all exterior prices above \(1/2\) to \(1/2\) at cost at most \(MB_++o(M)\). The cap in the two-spare-prime theorem counts distinct exterior primes. Its hinge reformulation follows by transferring the linear sum of exterior indicators with error \(O(\pi(M))\) and by target domination for the linear core valuation from counts of prime-power multiples. To pass from the hinge difference to (1) use \(X(a)-2\le(X(a)-2)_+\) for the full \(X\).

If \(n\ge cM\) and fixed \(c,\delta>0\) admit a sequence with \(\tau(A,I)\ge(2+\delta)n\), standard LP rounding forces its optimal prices to satisfy simultaneously
\[
 \sum_p w_p/p<1.263,\qquad
 B_-(w)\ge\delta n/M-o(1),\qquad B_+(w)\ge\delta n/M-o(1).
\]
In particular, a positive weighted mass of prices strictly between zero and \(1/2\), measured by distance to the nearer endpoint, and a positive weighted mass of excesses above \(1/2\) are both necessary. The residual conditions hold for each chosen \(y\to\infty\) satisfying \(\log y=o(\log M)\).
