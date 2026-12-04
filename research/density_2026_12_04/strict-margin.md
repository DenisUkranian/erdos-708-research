# A quantitative margin on the newly certified compact density interval

Take $\varepsilon=10^{-9}$, $C=1-\rho$, $\gamma_0(\rho)=(1-2\rho)/(1-\rho)$ and $m=16/32000000=5\cdot10^{-7}$. This argument applies to the new certificate bands only. Work along a convergent subsequence of counterexamples for which the limiting normalized dual is at least $2\rho-\varepsilon$. All transfer errors vanish in these limits. The two starting inequalities of the project immediately imply
$$
\Gamma\le\gamma_0(\rho)+2\varepsilon/C,\qquad E[1_A Y]\ge Cg-\varepsilon .
$$
Here $Y$ is any of the centered source residuals used in the tests: the original field, its conditional Bernoulli rounding on high primes, or its rounding on both high and upper primes. These randomizations preserve the mean conditional on the source row. The conclusions apply with any certified lower estimate for $g$.

The first inequality increases the allowed gamma value by less than $4\varepsilon$. Since this is below $m$, a witness must lie inside the original root box; the temporary upper bound allowed on the upper-prime variance in the last tests remains valid. In particular $|\mu-1|\le .401$. Every feasible lower bound on $g$ here is at most $1.401$. In fact $G$ is a lower estimate for the target mean of $(W-1)_+$, hence is at most $E_I W=\mu+o(1)$ on the full profile event, and $x=(\mu-1)_+$ satisfies the same bound.

Only the tests explicitly using the conditional source mean can weaken. For a finite tested shift $v\in[0,1/4]$, replace the squared term $(Cg)^2/\rho$ by $(Cg-\varepsilon)_+^2/\rho$, and the term $2vCg$ by $2v(Cg-\varepsilon)$. Since $(x-\varepsilon)_+^2\ge x^2-2x\varepsilon$ for $x\ge0$, the loss is at most $2(Cg/\rho+v)\varepsilon$.

For the closed-form test use its actual box lower bound $p=\max(0,p_0)$ for the mass of the event and its box lower bound $B\ge0$ on the residual on that event. These choices permit restriction to a subevent of mass $p$ using an independent uniform variable. The complement has total mean at most $-Cg+\varepsilon$. Cauchy on $A$, on the subevent and on the rest of the complement lower-bounds the second moment by
$$
\frac{(Cg-\varepsilon)_+^2}{\rho}
    + pB^2 +\frac{(Cg+pB-\varepsilon)_+^2}{C-p}.
$$
At $\varepsilon=0$ the right side is exactly $Cg^2/\rho+Cp(B+g)^2/(C-p)$. Throughout the new certificate, $.375\le\rho\le.392$, $.608\le C\le.625$, $0\le p<.583$ and $B\le.656$. The $p$ bound follows from $\nu\le.634$, $q\le.4055$, and $p_0\le\nu+q-\rho-q^2/2$. Thus $C-p>.025$ and the loss is bounded by
$$
2\left(\frac{Cg}{\rho}+\frac{Cg+pB}{C-p}\right)\varepsilon
 <110\varepsilon .
$$

For the auxiliary bands contained in $[.3700,.3750]$, use $C\ge.625$, $C\le.63$, $p<.598$, $g\le1.414$, $B\le.656$, and $C-p>.027$. The last error factor is still below 110. The upper bound on $p$ and the integer-arithmetic bounds for these bands are checked in `compatible-prefix.md`.

The baseline, source threshold telescoping without a forced mean, target-only and joint charges, cubic lower bounds, and Schur inequalities keep their original bounds. The finite-shift tests use the first loss, and the fully optimized complement test uses the second. Thus a gamma leaf still contradicts the witness, since $(110+4)\varepsilon<m$. A Schur leaf has upper gap at most $-m<-\varepsilon$. All arithmetic bounds here weaken estimates after the existing outward rounding; no new box traversal is required. The argument excludes every limiting witness with this gap, hence eventually, uniformly on the certified interval,
$$
 \sup_w\Phi_A(w)\le2n-5\cdot10^{-10}M,
 \qquad \tau(A,I)\le2n-2.5\cdot10^{-10}M .
$$
For the second statement use the primal vertex and $\pi(M)=o(M)$. No effective numerical starting value of $M$ is asserted.

As a numerical consequence, if $r_0$ is the smallest density in the machine-verified interval, the integral bound $2n$ extends down to $r_0-10^{-10}$. For $r_0-10^{-10}\le n/M<r_0$, enlarge $A$ to size $\lceil r_0M\rceil$. The integer cover of the enlarged set has size at most $2n+2\cdot10^{-10}M+2-2.5\cdot10^{-10}M\le2n$ eventually. This small extension comes from the analytic slack and uses no additional finite interval traversal.
