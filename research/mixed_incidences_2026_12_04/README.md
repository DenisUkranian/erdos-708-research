# Mixed prime divisors required for a dual value above twice the source size

**Status update.** This directory records the earlier partial results. The [external Lean proof and its analysis](../external_asymptotic_2026_12_04/) now give the unrestricted asymptotic.

Let $A\subseteq\{2,\ldots,M\}$, $n=|A|$, $J=\{1,\ldots,M\}$, and let $I$ consist of $M$ consecutive positive integers. Put $\rho=n/M$. For $0\le w_p\le1$, write $X_w(b)=\sum_{p\le M}w_pv_p(b)$ and

$$
 \Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+,
 \qquad x_+=\max(x,0).
$$

Use the cutoffs $y=\exp\sqrt{\log M}$ and $z=M^{1-(\log M)^{-1/4}}$. Put $P=\{p:y<p\le z\}$ and $\mu=\sum_{p\in P}w_p/p$. Errors are for $M\to\infty$ and are uniform in the prices, source and shift. A subscript $C$ on an error allows dependence on a fixed upper bound $C$ for $\mu$.

The [price-level theorem](price-levels.md) gives a stronger mass test using the second and third greatest prices. For $\mu\le4\rho$ it proves coefficient two through $\rho=\sqrt3/16$ using the moment envelope and through $\rho=11/100$ using [two savings in the triple count](eleven-percent.md). A [fixed-density optimal example](optimal-overlap-example.md) shows why the unsigned overlap costs alone cannot characterize a near-extremal solution.

## 1. Mixed products on the source

Partition the positively priced primes of $P$ into the heavy primes $H=\{p\in P:w_p>1/2\}$ and the light primes $L=\{p\in P:0<w_p\le1/2\}$. For a source integer $a$, let

$$
 K(a)=\#\{p\in H:p\mid a\},\qquad
 W_L(a)=\sum_{\substack{p\in L\\p\mid a}}w_p,\qquad
 E_{3,L}(a)=\sum_{\substack{p<q<r,\ p,q,r\in L\\pqr\mid a}}w_pw_qw_r .
$$

These quantities count distinct prime divisors. Define

$$
 B_A=\sum_{a\in A}\left[\binom{K(a)}2 W_L(a)
             +4\mathbf1_{\{K(a)=1\}}E_{3,L}(a)\right].
$$

**Theorem 1.** For $\mu\le C$ and every price vector,

$$
 \Phi_A(w)\le2n+B_A-D_I+o_C(M),\qquad D_I\ge0. \tag{1}
$$

The proof below gives the exact target term $D_I$. In particular $B_A=o(M)$ suffices for $\Phi_A(w)\le2n+o(M)$. An excess of $\delta n$ requires $B_A\ge\delta n+D_I-o_C(M)$. The prices below $y$ are arbitrary. For the coefficient-two conclusion, the existing large-mass estimate also covers $\mu\ge3-\sqrt3$ by a second-moment bound. [Large-mass estimate, Section 1](../asymptotic_2026_12_02/dual/FullMixedCore_RU.md)

If every $a\in A$ avoids products $h_1h_2\ell$ and $h\ell_1\ell_2\ell_3$ of distinct indicated heavy and light primes, then $B_A=0$ even when many source integers have pairs drawn from just one class. For instance, if every $h>M^\alpha$ and every $\ell>M^\beta$ with $2\alpha+\beta\ge1$ and $\alpha+3\beta\ge1$, both products exceed $M$.

### Proof of the mixed-product estimate

Write $s(b)=\sum_{p\le y}w_pv_p(b)$ and $d(b)=(1-s(b))_+$. Define $H'(b)=\sum_{p\in H,\ p\mid b}\min(w_p,d(b))$, define $L'$ analogously, and put $T=H'+L'$. The [pair-transfer argument](pair-transfer.md) gives

$$
 \Phi_A(w)-2n\le\sum_A(T-1-d)-\sum_I(T-d)_++o(M). \tag{2}
$$

Indeed, dropping primes above $z$ and repeated occurrences above $y$ costs $o(M)$ on the source and lowers the target penalty. For $W=\sum_{p\in P,\ p\mid b}w_p$ and $U=W-T$, the exact identity is $(s+W-1)_+=(s-1)_++U+(T-d)_+$. The target sum of $(s-1)_+$ dominates its canonical sum up to $o(M)$ by counting prime-power multiples and transferring $\min(s,1)$. Each component $\mathbf1_{p\mid b}(w_p-d(b))_+$ of $U$ transfers on the interval obtained by dividing the multiples by $p$. Positivity and $A\subseteq J$ give (2). [Profile transfer, Section 1](../density_2026_11_26/PROOF.md)

For both $Y=H'$ and $Y=L'$ we claim

$$
 \sum_J(Y-1-d)_+\le\sum_I(Y-d)_++o_C(M). \tag{3}
$$

At $d=0$ the loads vanish. On $0<d<\epsilon$ the source hinge is at most $Y$ and the target hinge at least $Y-\epsilon$. Transfer $\mathbf1_{\{0<d<\epsilon\}}Y$ one prime at a time, using the bounded small-profile coefficient $\mathbf1_{\{0<d<\epsilon\}}\min(w_p,d)\le w_p$ on the quotient by $p\le z$. This costs at most $\epsilon M+o(M)$.

On $d\ge\epsilon$ split the range into cells of width at most $\eta$ and freeze $d$ at $d_j\ge\epsilon$ in each cell. The threshold error is at most $\eta$ per position. Each clipped price changes by at most $w_p\eta/\epsilon$, since for $w_p<\epsilon$ it does not change at all. The sum of the original first-occurrence weights on either interval is at most $CM+O(\pi(z))$. Thus the total price-freezing error is $O(CM\eta/\epsilon)+o(M)$ for fixed $\epsilon,\eta$. The indicator of each cell depends only on the small-prime profile.

On a heavy cell the positive normalized prices $\min(w_p,d_j)/d_j$ lie in $[1/2,1]$ and the reciprocal mass of their support is at most $2C$. The filtered heavy comparison applies since $1+d_j\ge2d_j$. On a light cell the frozen prices are at most $1/2$. The filtered light comparison applies with background $1-d_j$ and multiplier equal to the cell indicator. Its proof permits an arbitrary bounded multiplier of the original small-prime profile, constant on each class of the enlarged core used there. Sum the finitely many comparisons and take $M\to\infty$, then $\eta\to0$, then $\epsilon\to0$. This proves (3). [Heavy comparison, equation (3)](../asymptotic_2026_12_02/dual/SubpowerCore_RU.md) · [Filtered light comparison, final section](../asymptotic_2026_12_02/dual/MixedPairCredit_RU.md)

For nonnegative arguments put $\Delta_d(x,v)=(x+v-d)_+-(x-d)_+-(v-d)_+\ge0$ and set

$$
 D_I=\sum_{b\in I}\Delta_{d(b)}(H'(b),L'(b)).
$$

For $t=1+d$, put $F=\min(H',t)+\min(L',t)-t$. Then $H'+L'-t=(H'-t)_++(L'-t)_++F$. Apply (3) to the two nonnegative source hinges, enlarging $A$ to $J$ for each, and subtract the target penalty in (2). The result retains the sign of the source remainder:

$$
 \Phi_A(w)-2n\le\sum_{a\in A}F(a)-D_I+o_C(M).
$$

If $K=0$, then $F\le0$. If $K=1$, then $H'\le d$ and $F_+\le(W_L-1)_+\le4E_{3,L}$. For the latter inequality, independently retain each light divisor with probability $2w_p$. Writing $N$ for the number retained, convexity and $(N-2)_+\le\binom N3$ give $(W_L-1)_+\le\mathbb E(N-2)_+/2\le\mathbb E\binom N3/2=4E_{3,L}$. If $K\ge2$, use $F_+\le W_L\le\binom K2W_L$. This proves (1).

## 2. A cubic moment bound and the allowed reciprocal mass

Let $e_j(a)$ be the elementary symmetric sum of degree $j$ in the weights of all distinct prime divisors of $a$ in $P$. Write

$$
 Q_A=\frac2M\sum_A e_2(a),\qquad T_A=\frac6M\sum_A e_3(a),\qquad
 c=\frac{14+5\sqrt{10}}{18}.
$$

**Theorem 2.** For every $t>0$,

$$
 \frac{\Phi_A(w)}M\le\rho\left(1+\frac t2\right)
              +\frac{Q_A}{4t}+\frac{cT_A}{6t^2}+o(1). \tag{4}
$$

The transfer error in (4) is independent of $t$ and no bound on $\mu$ is needed. At $t=1$, the condition $Q_A+(2c/3)T_A\le2\rho+o(1)$ suffices for coefficient two. An excess of $\delta n$ requires that same combination to be at least $(2+4\delta)\rho-o(1)$. Either the condition above or the earlier condition $Q_A\le\rho+o(1)$ is sufficient.

Let $R$ be the sum of the prices at a position after deleting one largest price, with $R=0$ for an empty list. Its clipped largest price contributes at most $d$, so $T-d\le R$. Dropping the nonnegative target penalty in (2) gives $\Phi_A(w)\le n+\sum_A R+o(M)$. For any finite list of nonnegative prices,

$$
 R\le\frac12+\frac12 e_2+c e_3 . \tag{5}
$$

To see this, fix a largest price $h$. The difference of the right and left sides is affine in each remaining coordinate on $[0,h]^k$, so it suffices to test vertices. There are $m$ copies of $h$ at a vertex, with other prices zero. The cases $m\le1$ and $h=0$ are immediate. For $m=2$ the inequality is $(h-1)^2\ge0$. For $m\ge3$, $h>0$, put $x=(m-1)h$ and $v=1/(m-1)$. The required lower bound on $c$ is

$$
 \frac{6[x-1/2-(1+v)x^2/4]}{(1-v^2)x^3}
      \le \frac{6(x-1/2-x^2/4)}{x^3}.
$$

The comparison follows from $v(x-1/2-x^2/4)\le x^2/4$, using $0\le v\le1$ and $x-1/2\le x^2/2$. Differentiation gives the global maximum of the expression on the right at $x=4-\sqrt{10}$, with value $c$. Taking $m\to\infty$ with $h=x/(m-1)$ shows sharpness in (5). Apply (5) to the prices divided by $t$ and multiply the result by $t$. Summing proves (4).

Counting multiples of distinct-prime products on $J$ gives $Q_A\le\mu^2$ and $T_A\le\mu^3$. For $\rho>0$, let $u=u(\rho)>0$ be the unique root of $\rho=u^2/2+2cu^3/3$. Then

$$
 \frac{\Phi_A(w)}M\le\rho+\mu f(\rho)+o(1),\qquad
 f(\rho)=\tfrac12(u+cu^2). \tag{6}
$$

When $\mu>0$, substituting $t=\mu/u$ in the mass version of (4) amounts to minimizing $\rho/(2u)+u/4+cu^2/6$ in $u$. The derivative gives the root above, and substitution gives $f$. The error in (2) is independent of the scale, so $\mu$ may also vary with $M$. At $\mu=0$, (2) gives the result directly. Thus $\mu\le\rho/f(\rho)+o(1)$ suffices at fixed positive density. After taking the large-$M$ limit at each fixed density, the new upper endpoint is asymptotic to $\sqrt{2\rho}$ as $\rho\downarrow0$.

| Density $\rho$ | Pair-bound endpoint $\sqrt{\rho}$ | Cubic-bound endpoint $\rho/f(\rho)$, rounded |
| ---: | ---: | ---: |
| 0.001 | 0.031623 | 0.043691 |
| 0.010 | 0.100000 | 0.132340 |
| 0.0625 | 0.250000 | 0.307514 |
| 0.300 | 0.547723 | 0.608468 |
| 0.330 | 0.574456 | 0.633414 |

For $\mu=4\rho$, inequality (6) gives $\Phi_A(w)/n\le1+4f(\rho)+o_\rho(1)$, at most $1.091552+o_\rho(1)$ at $\rho=0.001$ (rounded up). This family satisfies the coefficient-two estimate for $0<\rho\le\rho_*=0.090736222\ldots$, where $u_*=(1+\sqrt{1+2c})^{-1}$ and $\rho_*=u_*^2/2+2cu_*^3/3$.

## 3. Optimality and shared incidences at prices up to one third

In this section use **all** primes up to $M$, counting their full valuations. Let $w$ be an exact dual optimum and $z_b\in[0,1]$ an optimal fractional cover. Write $\mathcal O=\Phi_A(w)=\sum_I z_b$. A positive price implies $\sum_I z_bv_p(b)=\sum_A v_p(a)$. Moreover $z_b>0$ implies $X_w(b)\ge1$, and $z_b<1$ implies $X_w(b)\le1$. Define

$$
 C_b=\sum_{0<w_p\le1/3}w_pv_p(b),\qquad
 B_b=\tfrac12\sum_{1/3<w_p\le2/3}v_p(b)+\sum_{w_p>2/3}v_p(b).
$$

For each $p$ with $0<w_p\le1/3$, put

$$
 U_p=\sum_{\substack{b\in I\\B_b<1}}z_bv_p(b),\qquad
 V_p=\sum_{\substack{b\in I\\B_b+3C_b/2>1}}(1-z_b)v_p(b).
$$

**Theorem 3.** Every such optimum satisfies

$$
 \mathcal O\le2n+\tfrac32\sum_{0<w_p\le1/3}w_p\min(U_p,V_p)+o(M). \tag{7}
$$

Consequently, an excess of $\delta n$ requires $\sum_p w_p\min(U_p,V_p)\ge2\delta n/3-o(M)$ on this set of primes. Also $U_p\le\sum_Av_p(a)$, so the error above $2n$ is at most $\tfrac32\sum_{a\in A}C_a+o(M)$.

Here are the rounding details. If $X_w\le1$, then $B\le1$. Three occurrences priced above $1/3$ would already exceed one, as would an occurrence above $2/3$ together with another above $1/3$. If $X_w\ge1$, then $B+3C/2\ge1$. Indeed, $B<1$ implies either $B=0$ with $C\ge1$, or $B=1/2$ with $C\ge1/3$. Round prices above $1/3$ as in $B$. For each remaining positive price choose either zero or $3w_p/2$. The resulting prices belong to $[0,1/2]\cup\{1\}$.

The gap $D(x,z)=(x-1)_+-z(x-1)$ is convex in $x$. With all low prices deleted the exact row gap is $e_b=z_b(1-B_b)_+$. With all low prices raised the exact gap is $f_b=(1-z_b)(B_b+3C_b/2-1)_+$. Both vanish if $C_b=0$. Otherwise, let $R_b$ be the share of the original load $C_b$ carried by primes chosen for a raise, counting multiplicity. Convex interpolation bounds the gap by $(1-R_b/C_b)e_b+(R_b/C_b)f_b$. Define

$$
 u_p=\sum_{\substack{b\in I\\C_b>0}}\frac{v_p(b)e_b}{C_b},
 \qquad v'_p=\sum_{\substack{b\in I\\C_b>0}}\frac{v_p(b)f_b}{C_b}.
$$

The summed interpolation bound is linear in each choice, so choosing the cheaper endpoint separately for each prime bounds the total gap by $\sum_pw_p\min(u_p,v'_p)$. The two threshold implications give $u_p\le3U_p/2$ and $v'_p\le3V_p/2$. Every positive rounded price was positive originally and its primal constraint is tight. Thus the sum of row gaps is the exact difference between the optimum and the rounded dual value. This also holds at a unit original price because the bounded optimum attains the unbounded nonnegative-price dual optimum, by clipping prices above one. Apply the two-threshold theorem to the rounded field to obtain (7). [Gap identity and one-third comparison](../asymptotic_2026_12_02/dual/OptimalThird_RU.md) · [Two-threshold theorem](../asymptotic_2026_12_02/dual/FullMixedCore_RU.md)

One can retain the source deficit as well. For every $D\subseteq A$, the same argument gives

$$
 \mathcal O-2n\le\sum_{a\in D}(B_a-2)
  +\sum_{0<w_p\le1/3} w_p\min\left(u_p,\ v'_p+\tfrac32\sum_{a\in D}v_p(a)\right)+o(M).
$$

Indeed, for the rounded load $Y$, the two-threshold theorem gives $\Phi_A(Y)\le\sum_A\min(Y,2)+o(M)\le2n+\sum_D(Y-2)+o(M)$. On $D$, the effect of each raise is linear in the valuation sum of the chosen prime.

## 4. An exact optimum with a large pair moment

Fix $1/3<\alpha<1/2$ and take $M=r^2$ over primes $r\to\infty$, with $I=J$. Give unit price to primes $S=\{p:M^\alpha<p\le\sqrt M\}$ and zero price to all others. Let $A$ consist of the integers up to $M$ with exactly two occurrences from $S$, counting multiplicity. Three occurrences are impossible, and $M\in A$. The dual value is $2n-n=n$. The indicator $\mathbf1_A$ is a feasible cover of value $n$, so both solutions are optimal.

Put $\lambda=\log(1/(2\alpha))$. Mertens' estimate and a count of multiples of $pq\le M$ give $n/M\to\lambda^2/2>0$. Each floor error is at most one, there are $O(\pi(\sqrt M)^2)=o(M)$ pairs, and the total density of multiples of squares of primes in $S$ is $o(1)$. Every source integer with distinct $S$-divisors contributes exactly one pair. Hence $Q_A=2n/M+o(1)$. Choosing $\alpha$ close to $1/2$ gives arbitrarily small positive limiting densities. This precludes a deduction of $Q_A\le\rho+o(1)$ from optimality alone. The objective here equals $n$.

## 5. A logarithmic correction to the pair moment

For $p\in P$, put $t_p=\log p/\log M$. Write $G(x,y)=2xy-\min(x,y)^2$, and $A_{pq}=\{a\in A:pq\mid a\}$. The bound $\Phi_A(w)/M\le\rho+\sqrt{\rho Q_A}+o(1)$ holds with $Q_A$ replaced by

$$
 Q_A^{\log}=Q_A-\frac1M\sum_{\substack{p<q\\p,q\in P}}
       (t_p+t_q)G(w_p,w_q)|A_{pq}|.
$$

For a source row, define $d_i=\sum_{j\ne i}G(w_i,w_j)$. The function $G$ is nondecreasing in each argument, so one of the largest prices $h$ has maximum degree $d_{\max}$: the common edge cancels in a comparison of two degrees. Removing $h$ leaves the sum $R$ with

$$
 2e_2-R^2=2hR-\sum_{i\ne\max}w_i^2=d_{\max}.
$$

Since the product of the distinct prime divisors divides $a\le M$, their $t_i$ sum to at most one. Thus $\sum_i t_i d_i\le d_{\max}$. Expand the sum on the left over unordered pairs to bound $R^2$, sum over $A$, and use Cauchy–Schwarz as in the pair-transfer proof. For instance, equality in the finite row bound holds for a row with two positive prices when the costs of those primes sum to one.

## Formal verification and remaining range

The finite rational inequalities below run with Lean 4.30.0 and its standard library.

| Source | Scope of the Lean check |
| --- | --- |
| [TailPair.lean](TailPair.lean) | Square of the residual after removing one maximum |
| [MixedIncidence.lean](MixedIncidence.lean) | Mixed triples and quadruples, including the one-heavy-prime case |
| [TripleRow.lean](TripleRow.lean) | Scaled cubic row inequality with the rational constant $5/3$ |
| [LightOverlap.lean](LightOverlap.lean) | The two rounding implications and the row gap interpolation |
| [GeometryPair.lean](GeometryPair.lean) | Weighted degree correction with nonnegative costs of total at most one |

From this directory run each file with Lean, for example:

    lean TailPair.lean
    lean MixedIncidence.lean
    lean TripleRow.lean
    lean LightOverlap.lean
    lean GeometryPair.lean
    lean RankThreeCap.lean
    lean TieredLayer.lean
    lean DoubleSavings.lean

The sharp real constant in (5), analytic transfer, and asymptotic deductions have written proofs above. The earlier mixed-incidence estimates led to the simultaneous necessary conditions (1), (4), and (7). The external proof establishes the unrestricted result by constructing a single comparison polynomial. The values $0.300$ and $0.330$ in the table impose the accompanying bounds on $\mu$.

## Stronger bound using the reserved primes

The [three greatest prices](rank-three-cap.md) give the sufficient conditions $Q_A/2+T_A/3\le\rho+o(1)$ or $Q_A\le3\rho/2+o(1)$. For $\mu=4\rho$ these extend the coefficient-two range to $0.0989109809\ldots$. The same note restricts the mixed-product obstruction to small-prime load below one half.
