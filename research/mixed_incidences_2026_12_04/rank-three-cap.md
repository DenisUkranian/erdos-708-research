# A pair and triple criterion using the three greatest prices

Use the [notation and cutoffs of the mixed incidence theorem](README.md). On each source integer take the three greatest prices of distinct prime divisors from the middle range $P$, in decreasing order $h,b,d$, padding missing entries with zero. Write $S=b+d$ and let $e_j$ be the elementary symmetric sums of the full row. Set $Q_A=2\sum_A e_2/M$ and $T_A=6\sum_A e_3/M$.

**Theorem.** Uniformly over sources, shifts and prices,
$$
 \frac{\Phi_A(w)}{M}
 \le \rho+\min\left\{
     \frac{5\rho+2Q_A+4T_A/3}{9},
     \sqrt{2\rho Q_A/3}
                         \right\}+o(1).
$$
Thus either $Q_A/2+T_A/3\le\rho+o(1)$ or $Q_A\le3\rho/2+o(1)$ suffices for $2n+o(M)$. A value of at least $(2+\delta)n$ at fixed positive density requires both
$$
 Q_A/2+T_A/3\ge (1+9\delta/4)\rho-o(1),
 \qquad Q_A\ge\tfrac32(1+\delta)^2\rho-o(1).
$$

**Why three prices suffice.** The [two reserved primes theorem, (2)](../asymptotic_2026_12_02/dual/TieredSpares_RU.md) bounds the objective by $n+\sum_A C(a)+o(M)$. The theorem first discards a prime divisor of greatest price, then reserves the two numerically largest remaining primes. Consequently $C(a)\le S(a)$. For the middle-range convention first set all prices at primes above $z$ to zero. The full objective is at most the resulting objective plus the lost source valuations. These sum to $o(M)$ by the reciprocal-prime estimate and the bound for repeated large factors. Apply the reserved-primes theorem with the lower cutoff $y$. Its definition uses distinct exterior prime divisors and allows arbitrary small-prime prices.

**Row inequalities.** Keeping only the three displayed prices lowers $e_2,e_3$. Lowering $h$ to $b$ also lowers them. It is enough to prove
$$
 9(b+d)\le 5+4(b^2+2bd)+8b^2d.
$$
Both sides are affine in $d\in[0,b]$. At $d=0$ the difference factors as $(1-b)(5-4b)$. At $d=b$ it is $(2b-1)^2(2b+5)$. Both are nonnegative since $0\le b\le1$. Independently,
$$
 4(b^2+2bd)-3(b+d)^2=(b-d)(b+3d)\ge0.
$$
Sum the first inequality, or apply Cauchy–Schwarz to the second one. The two resulting estimates prove the theorem. [Lean 4.30.0 checks both row inequalities for rational prices](RankThreeCap.lean). The algebra above applies to real prices.

## Admissible reciprocal mass

Since $Q_A\le\mu^2$ and $T_A\le\mu^3$ by counting multiples on $[1,M]$, either of the following conditions suffices:
$$
 \mu^2/2+\mu^3/3\le\rho,\qquad \mu^2\le3\rho/2 .
$$
The first condition allows more mass for $0<\rho<1/6$ and the second for $\rho>1/6$. They agree at $(\rho,\mu)=(1/6,1/2)$. For example, the critical mass is approximately $0.04407841$ at $\rho=0.001$, $0.67082039$ at $0.300$ and $0.70356236$ at $0.330$. When $\mu=4\rho$, the first inequality reads $8\rho+(64/3)\rho^2\le1$, extending this family's coefficient-two range to
$$
 \rho\le \frac{2}{8+\sqrt{64+256/3}}=0.09891098093474\ldots .
$$
These are sufficient conditions on the prices. In particular, the cited values at densities $0.300$ and $0.330$ do not prove unrestricted bounds at those densities.

**Sharpness in a moment relaxation.** Consider arbitrary source-row distributions of total mass $\rho$ subject only to $0\le w\le1$, $\int e_2\le\mu^2/2$, and $\int e_3\le\mu^3/6$. At the first critical boundary with $\mu\le1/2$, assign mass $m=4\mu^3/3$ to three equal prices $1/2$ and mass $\rho-m$ to two unit prices. The masses are nonnegative. Direct substitution gives $\int S=\rho$, $\int e_2=\rho-m/4=\mu^2/2$, and $\int e_3=m/8=\mu^3/6$. At the second critical boundary with $\mu\ge1/2$, use three equal prices $1/2$ on every row. Then $\int S=\rho$, $\int e_2=3\rho/4=\mu^2/2$, and $\int e_3=\rho/8\le\mu^3/6$. At any strictly larger mass both budgets have slack relative to these rows, and increasing the triple prices slightly gives $\int S>\rho$. This identifies the exact reach of these two budgets in the relaxation. Arithmetic divisibility and target penalties impose additional constraints in the original problem.

## Small-prime profiles with load at least one half

There is a separate refinement of the [mixed product criterion](README.md#1-mixed-products-on-the-source). In its notation let $s$ be the small-prime load and $d_0=(1-s)_+$. On the profile $s\ge1/2$ every clipped exterior price $\min(w_p,d_0)$ is at most $1/2$. Apply the filtered light-price comparison (3) of that note to the *entire* clipped exterior sum on this profile. Indeed the indicator of the profile depends only on the small primes. At $d_0=0$ the sum vanishes, at $0<d_0<\epsilon$ the linear transfer has cost at most $\epsilon M+o(M)$, and elsewhere the same finite grid gives the comparison for frozen prices. On this profile the signed source sum in (2) is at most the canonical positive hinge, which is covered by the full target hinge.

Apply the signed mixed estimate only on the complementary profile $s<1/2$. Under its stated bounded-mass hypothesis this proves
$$
 \Phi_A(w)\le2n+
 \sum_{a\in A:\,s(a)<1/2}\left[\binom{K(a)}2W_L(a)
           +4\mathbf1_{K(a)=1}E_{3,L}(a)\right]
 -\sum_{b\in I:\,s(b)<1/2}\Delta_{d_0(b)}(H'(b),L'(b))+o_C(M).
$$
Thus only the low-core profile can supply a positive mixed excess. The unrestricted positive-density dual estimate remains open.
