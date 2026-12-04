# A lower bound for the target hinge on each upper-prime progression

Let $A\subseteq[2,M]$, $n=|A|$, $M=\max A$. Let $I$ have $M$ consecutive integers. This note uses the source variance, profile transfer, nested prefixes, integer Schur bound, and 24 outward-rounded band constants of the [previous density theorem](../density_and_gluing_2026_11_26/DENSITY_THRESHOLD.md), including its [original verifier](../density_and_gluing_2026_11_26/verify_density.cpp). The following additional estimates apply for arbitrary target shifts and all prices.

For the canonical lower-prime pool let $L$ be its load, $R_i$ its initial segment compatible with an upper prime from band $i$ and two lower primes, $L_i$ that segment's load, $r_i=\sum_{p\in R_i}w_p/p$, $a_i=\sum_{p\in R_i}w_p(1-w_p)/p$. Put $F_i=r_i-r_i^2/2+c a_i^2/2$, where $c=0$ suffices for the basic Jensen bound. The cap lemma in the accompanying text permits $c=1/4$ or $1/2$. Its pointwise inequality for a list of unit-capped prices $v_j$, $b_j=v_j(1-v_j)$, is
$$\min(\textstyle\sum_j v_j,1)\ge \sum_jv_j-\sum_{h<j}v_h v_j+c\sum_{h<j} b_h b_j.$$
At $c=0$ the two-term Bonferroni inequality for independent thinning suffices. Fix an upper label $p$ in band $i$. Conditional on its occurrence, the lower terms and pair terms in this polynomial all transfer on each small-prime profile, in the precise summed-error sense of the cited uniform sieve theorem. The triple moduli are at most $M^{1-3\eta}$ as in the old proof. The omitted positive diagonal from replacing the last pair sum by $a_i^2/2$ costs $o(1)$ uniformly, since all lower primes exceed $\exp\sqrt{\log M}$. Thus the conditional average of $\min(L_i,1)$ is at least $F_i$ in the transferred estimates. Equivalently one can use the two affine minorants 0 and $w_p-1$ plus this polynomial, switching by $w_p+F_i-1\ge0$ before transferring. This avoids dividing by a possibly tiny profile probability.

For all target positions, if $U$ denotes the set of upper labels present, with threshold $t=(1-L)_+$ one has
$$
 (L+\sum_{p\in U} w_p-1)_+ -(L-1)_+
 = (\sum_{p\in U} w_p-t)_+
 \ge \sum_{p\in U}(w_p-t)_+
 \ge \sum_{p\in U}(w_p-1+\min(L_{i(p)},1))_+.
$$
There is exactly one term per upper label. Thus the existing lower-only hinge bound $P_{\rm pure}$ and the following mixed lower bound can be used together:
$$G\ge P_{\rm pure}+\sum_i\sum_{p\in i}\frac{(w_p+F_i-1)_+}{p}.$$
Write $q_i=\sum_{p\in i}w_p/p$, $q=\sum_iq_i$, and $C_i$ for the upper bound on the unweighted harmonic mass of the band. Denote the double sum by $H$. With $B_Q=\sum_{p\text{ upper}}w_p(1-w_p)/p$,
$$
 H\ge H_0=\big[q-\sum_i C_i(1-F_i)\big]_+,\qquad
 H\ge \sum_i q_iF_i-B_Q .
$$
For the second bound multiply the nonnegative hinge by $w_p$ before using its affine bound. One also has
$$ B_Q+2H\ge \sum_i q_iF_i+H_0.$$
Indeed $w(1-w)+(w+f-1)_+\ge wf$ for $w,f\in[0,1]$: check the intervals $w\le1-f$ and $w\ge1-f$, on the latter the difference is $(1-w)(w+f-1)$. The lower endpoints of $F_i$ in the verifier include the cap correction; in the $c=1/2$ version $a_i$ is bounded below by the maximum of 0, $b-(\ell-r_i)$, and $e-(r_{16}-r_i)_+$, where $b$ is the whole lower charge and $e$ its 16th-prefix charge. The last mass difference is at most $(c_i-c_{16})_+$ in the notation for the old prefix losses. The $F_i$ lower endpoints decrease in $i$, so their minimum weighted sum is obtained by filling bands from the last down. For the combined inequality including forbidden-pair source cost, minimize the sum of the combined cost coefficients under the band caps as in the original verifier, using its existing affine source slope.

In addition to the old tests, the new program uses the old closed-form source variance estimate from the last paragraph of the previous density theorem. For $C=1-\rho$, $p=[P(D)]_+$ for the fully rounded upper and high event, $B=1-\mu+\rho/C\ge0$ in the accepted box domain,
$$
 \Gamma\ge|\mu-1|+b+\nu^2+D+2(g-x)+\frac{C}{\rho}g^2+\frac{Cp}{C-p}(B+g)^2 .
$$
The last coefficient is increasing in $p$ and decreasing in $C$. The code uses the upper box $C$, the lower box $p$, rounds both divisions down, and uses the lower bound $\rho/C-(\mu-1)_+$ for $B$. The direct Schur and other source tests use the new lower $g$ in the same manner as before. The old uniform fixed strict margin at every terminal box pays for the $o(M)$ transfer and at most $\pi(M)=o(M)$ positions added by LP vertex rounding. Hence the certified ranges have the eventual ordinary integral bound $\tau(A,I)\le2n$ as well as the uniform dual upper bound.

For the new integer products, throughout the admitted domain $0.375\le\rho\le0.396$, $q\le0.4055$, $\nu\le0.634$ by the root cut in the verifier. The lower event estimate $p_0\le\nu+q-\rho-q^2/2<0.583$, because half the certified forbidden term is at most $q\nu$. Thus the coefficient $p_0/(1-p_0/C_{\rm upper})<18$. The lower bound $g_{\rm new}$ is at most $1.531$ using $P_{\rm pure}\le\ell^2/2$, $\ell\le1.5$, $q\le0.4055$. Even the weaker bound $P_{\rm pure}\le\ell^2$ suffices. The products in the closed form are strictly below 210 times the squared grid unit, safely within signed 64-bit arithmetic; the remaining new terms are smaller. Domain boxes with inconsistent endpoints also satisfy the weaker estimates by inspection, since the pure estimates drop nonnegative losses and $r_{\rm low}+t_{\rm low}\le1.5$. Portability requires a C++17 compiler with 64-bit std::int64_t. Sequential and OpenMP runs verify the same closed interval coverings.

## A second-moment bound for conditional lower loads

The supplied verifier uses this refinement. Let $T=\min(L_i,1)$ on the upper-prime progression. From $T^2\ge\min(\sum_{p\in R_i}w_p^2 1_{p\mid b},1)$, applying the ordinary two-term cap bound to squared prices shows that $E T^2\ge h-h^2/2+o(1)$ with $h=r_i-a_i$. The old estimate $ET\le r_i$ gives, from $(T-d)_+\ge T(T-d)$ on $[0,1]$, the additional conditional lower bound $S_i-(1-w)r_i^{\rm up}$ at upper price $w$, where $S_i$ is a lower endpoint for $h-h^2/2$; $h\le r_i\le1$ throughout. All comparisons are uniform after weighting by a small-prime profile event as above.

Thus the true conditional increment is at least the maximum of three affine functions of $w$, with slopes $0,r_i^{\rm up},1$ and corresponding intercept subtractions $0,r_i^{\rm up}-S_i,1-F_i$. For each $\lambda=j/8$, $1\le j\le8$, interpolate the intercepts to give a valid lower affine function of slope $\lambda$, using the smaller intercept from the $0,1$ chord and the appropriate pair involving the middle point. Aggregate over labels and then bands, subtracting the sum of $C_i$ times the respective intercept. Take the maximum over the slopes, zero, and the previously established raw estimate. In the coupled gamma test $B_Q+H\ge\sum q_i F_i$ and $H$ independently exceeds the best raw bound, so their sum is valid even if the best raw bound uses the second-moment test.

All interpolation numerators are bounded by two squared grid units. With $\lambda>0$, no division by $r_i^{\rm up}=0$ is attempted. At $r_i^{\rm up}=1$ the other interpolation branch is omitted. The total charge of the chosen lower pool coincides with the entire lower charge on boxes entering any of these tests: the certificate restricts $\mu$ to at most $1.401$, below the pool-mass cap $1.5$.

## Pure cubic test

For $S=L$ and $0\le t\le2$, the polynomial $(S-1)(2tS-t^2S^2)$ lies below $(S-1)_+$ for every $S\ge0$. Indeed, if $S\le1$ then $0\le t S\le2$, and if $S\ge1$ then $2tS-t^2S^2\le1$. On a small-prime profile the first three lower-pool moments transfer. With $h=\sum w_p^2/p=\ell-b$ and $k=\sum w_p^3/p\le h$, these moments are the reciprocal independent-model expressions $\ell$, $\ell^2+h$, $\ell^3+3\ell h+k$ up to the vanishing repeated-label diagonal errors. Consequently the pure target contribution is at least $2t A-t^2 B+o(1)$, with $A=\ell^2-b$ and $B=\ell^3+2\ell^2-3\ell b$. For a box bound $A$ from below and $B$ from above by its safe endpoint products. When $A_{\rm lo}>0$ and $B_{\rm hi}\ge A_{\rm lo}/2$, take $t=A_{\rm lo}/B_{\rm hi}$; otherwise use $t=2$ when $A_{\rm lo}>0$. Keep the maximum of this polynomial bound and the older pure lower bound. Nothing is combined additively with another pure hinge bound.

## Complement mean without randomizing the original weights

On a hypothetical violating sequence, put $C=1-\rho$ and $r=E[1_A Y_0]$. The ordinary unrounded original source residual has $r\ge Cg-o(1)$ and $E[Y_0]=o(1)$ by the variance and transfer argument. Cauchy on the disjoint classes $A,A^c$ bounds its second moment by
$$
R=E[Y_0^2]\ge r^2/\rho+r^2/C-o(1)\ge (C/\rho) g^2-o(1).
$$
This second-moment bound uses neither the high nor the upper rounding charges. In particular it holds without a lower bound on any retained-label event. By the original gamma identity it can be added to each lower estimate on $|\mu-1|+b+\nu^2+D+B_Q+2(g-x)$, with no variance source-event term present. The code uses a first test adding it to the ordinary baseline combined with the hinge gain. Its later test takes the larger of the baseline with the strengthened hinge gain and the slope-free joint target cost from the conditional prefix estimate. For the Jensen cost, $B_Q+2(g-x)\ge 2(P_{\mathrm{pure}}-x)+H_0+\sum_i q_iF_i$; combine $\sum_i q_iF_i$ with $D$ under the band capacities. The unrounded residual remains wholly available in this test. The checker rounds down $(1-\rho_{\mathrm{hi}})\,g_{\mathrm{lo}}^2/\rho_{\mathrm{hi}}$. When the admissible price charge is restricted by the previous gamma failure condition, this same residual bound applies to every box that still requires verification.

## Recovering compatible lower mass from its variance charge

Write $c_i$ for the upper bound on the unweighted harmonic mass of the lower labels above the compatibility cutoff for band $i$. The old rank prefix $R_i$ has weight $r_i=\min(1,(\ell-c_i)_+)$ and lies below this cutoff up to vanishing endpoint errors. Its charge is $a_i$. Let $O$ consist of the excluded lower labels above the cutoff, and write $d=\sum_{p\in O} w_p/p$. The set $O$ lies outside the rank prefix, hence its weighted second moment is at most the second moment of that whole tail. Cauchy–Schwarz gives
$$
d^2\le\left(\sum_{p\in O}1/p\right)\left(\sum_{p\in O}w_p^2/p\right)
\le c_i(\ell-r_i-b+a_i)+o(1).
$$
By the arithmetic-geometric mean inequality and $d\le c_i+o(1)$,
$$
d\le\min\{c_i, (c_i+\ell-r_i-b+a_i)/2\}+o(1).
$$
For a box use the upper endpoint of $\ell-r_i$, the lower endpoint of $b$, and the previously available upper bound on $a_i$. If the latter tail second-moment upper bound is negative on an inconsistent box, replace it with zero. After subtracting the resulting upper bound on $d$ from the lower bound for $\ell$, clip to $[0,1]$ to obtain $r_i^*$. A nested compatible prefix can attain the larger of $r_i^*$ and the actual rank prefix weight, and retains its charge. Replacing $r_i$ by $r_i^*$ in the first moment lower bound $f(r_i)+a_i^2/4$ therefore improves the bound, with the existing lower endpoint of $a_i$ unchanged. For any band a first cap bound from a higher-index (stricter) compatible prefix is valid, hence the code takes suffix maxima before minimizing the weighted band costs. The middle affine slope still comes entirely from the old rank prefix and its old second-moment bound. Both first and second moment anchors lower-bound the same true conditional hinge, so the interpolation remains valid.
