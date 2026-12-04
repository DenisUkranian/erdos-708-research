# A larger compatible lower-prime prefix

For upper band $i$ let $O_i$ be the lower primes in the chosen pool which lie above its compatible exponent cutoff $(1-a_i)/2-\eta$. The previous density proof bounds their unweighted reciprocal mass by $c_i+o(1)$. Let $R_i$ be the *previous* smallest-prime prefix of weighted mass $r_i=\min(1,(\ell-c_i)_+)$, let $T_i$ be its complement inside the chosen pool, and put $t_i=\ell-r_i$. Write $a_i'$ for the variance charge $\sum_{R_i}w_p(1-w_p)/p$ and $b$ for the whole lower charge. Inside the root boxes the whole lower mass is below $1.5$, so the lower pool has its entire charge $b$. The old prefix can be chosen inside the compatible part, with the $o(1)$ rounding from its final prime, hence $O_i\subseteq T_i$ up to negligible weighted mass.

Put $m_i=\sum_{O_i} w_p/p$. Cauchy's inequality gives
$$
 m_i^2\le\left(\sum_{O_i}\frac1p\right)
           \left(\sum_{O_i}\frac{w_p^2}p\right)
      \le c_i(t_i-b+a_i')+o(1).
$$
The second factor is bounded by the full squared-price mass of $T_i$. Thus an upper estimate for the excluded weighted mass is
$$
 m_i\le\min\{c_i,\sqrt{c_i(t_i-b+a_i')}\}+o(1)
 \le\min\{c_i,(c_i+t_i-b+a_i')/2\}+o(1).
$$
The last bound uses only a half-sum and is convenient for outward integer rounding. Choose a new compatible smallest-prime prefix of weighted mass $\min(1,\ell-m_{i,{\rm upper}})$, keeping at least the previous prefix. It has variance charge at least the old lower bound on $a_i'$. Applying the pair correction to the new prefix raises the first-moment lower estimate of the clipped load. The second-moment affine lower bound from the old prefix is still valid for the full upper-prime hinge: it can be taken side by side with the new first-moment bound. This avoids assuming any old upper bound on $r_i$ for the larger prefix.

The true compatible sets decrease with the upper-band index. A certified first-moment lower estimate for a later band also applies to an earlier band, since both bounds transfer the same reciprocal single and pair moments there and the later cutoff is admissible. A suffix maximum therefore restores monotone cost coefficients for the greedy fill even if conservative box endpoints disturb their order. Alternatively one can explicitly sort the individual band lower bounds for the minimization.

The auxiliary verifier chooses the *full* compatible prefix up to weight one. Its charge is also at least $b-c_i/4-(\ell-1)_++o(1)$, since the charge of $O_i$ is at most one quarter of its raw reciprocal mass and any additional trimming to one costs at most $(\ell-1)_+$ in weighted mass. This can raise the lower endpoint for the pair term.

For the additional runs whose density endpoints are in $[.3700,.3750]$ the root bound is $|\mu-1|<.414$, so the lower pool is still complete ($\mu<1.414<1.5$), and $\nu\le.644$ on the root box. The old gamma inequality discards larger coordinates. The lower bound on the event never exceeds $.644+.4055-.3700-.4055^2/2<.598$; here $q-q^2/2$ is increasing up to $.4055$. Also $C\ge.625$, and the conservative lower $B=(\rho/(1-\rho)-(\mu-1)_+)_+$ is valid and nonnegative since $.3700/.6300-.414>0$. Therefore the denominator $C-p$ exceeds $.027$ and the coefficient in the closed-form test stays below 15. The squared and cube factors added to the code are bounded exactly as in the adjacent certified ranges; the additional charge terms are smaller than two grid units. These checks preserve signed 64-bit safety and the original strict arithmetic margin. At the new prefix the cap $r\le1$ stays in force. For the weaker full limiting statement the original strict margin suffices without perturbing the witness.

The unrounded variant gives a separate lower bound for the original source residual $R$, before any Bernoulli rounding. In a limiting witness, $E[1_A Y_0]\ge Cg$ and $E[Y_0]=0$, $C=1-\rho$. Cauchy on $A$ and on its complement gives
$$R\ge (Cg)^2/\rho+(Cg)^2/C=Cg^2/\rho.$$
This holds even when the lower bound on the rounded unit event is zero. It retains both upper and high price-variance budgets. Therefore it may be added either to the baseline plus $2(g-x)_+$, or to the separate Jensen target bound in which each band contains only its cost $F_i$ and its forbidden-pair cost, with no source threshold slope. The latter follows directly from $B_Q+2H\ge\sum_iq_iF_i+H_0$. The code may use the conditional upper bound on $B_Q$ to strengthen $g$ because any remaining witness already lies below the strict gamma goal. With a perturbed dual witness of gap $\varepsilon$, the unrounded lower bound becomes $(Cg-\varepsilon)_+^2(1/\rho+1/C)$. The possible loss is at most $2g\varepsilon/\rho$, below the bound in `strict-margin.md`.
