# Erdős–Surányi problem 708. A pair coefficient for prices from 31/50

Let $J=[1,M]\cap\mathbb Z$, let $I$ be any interval of $M$ consecutive positive integers, and put $y=M^{o(1)}$, $0\le t_0\le1$ and $X(v)=\sum_{p\le M}w_pv_p(v)$ with $0\le w_p\le1$. If every nonzero price $w_p$ for $p>y$ is at least $31/50$, the following holds uniformly in the prices and shift:
\[
 \sum_{v\in J}(t_0+X(v)-2)_+
 \le \sum_{v\in I}(t_0+X(v)-1)_++o(M).
 \tag{1}
\]
Prices on primes up to $y$ are arbitrary. This extends the [comparison for prices from $16/25$](ProductHinge_RU.md). The error $o(M)$ gives $o(n)$ whenever $n\ge cM$ for some fixed $c>0$.

## Pair certificate

Write $a=31/50$, $h=(2a-1)(4-3a)/a=642/775$ and $g=(2a-1)/a^2=600/961$. Count each exterior label once in increasing order of its prime, with costs $x_p=\log p/\log M$ and reciprocal weights $r_p=1/p$. A mask $B$ is admissible when $\sum_{p\in B}x_p\le1$. The monomial $y_E$ equals $1_{E\subseteq B}$ and is admissible when $E$ is admissible. Its reciprocal moment is $\mathcal R(y_E)=\prod_{p\in E}r_p$.

For the current $q$ put $w=w_q$. Let $C$ consist of the predecessors $p<q$ satisfying $2x_p+x_q\le1$ and $D$ the other compatible predecessors, that is, $x_p+x_q\le1$. An admissible mask containing $q$ has at most one label from $D$. For $p\in C\cup D$ put
\[
 u_p=1-(1-w_p)/w,\qquad
 k_{pj}=\min(u_p w_j,u_j w_p)/h.
\]
Then $0\le 2-1/a\le u_p\le w_p$ and $u_p\ge g w_p$. The latter follows by monotonicity of $u_p/w_p=1/w+(1-1/w)/w_p$ in $w_p$ and in $w$ on the respective intervals.

Write $L$ for the load of earlier labels present in a row. On the source use the following polynomial upper bound for the increment:
\[
 V_q=w\sum_{p<j<q:\, x_p+x_j+x_q\le1}k_{pj}y_{qpj}
 \quad\text{for}\quad y_q\big((L+w-2)_+-(L-2)_+\big).
\]
With zero or one predecessor the actual increment vanishes. With two it equals $w(u_p+u_j-1)_+\le w u_pu_j\le wk_{pj}$. With at least four predecessors six pairs already cover $w$ since each $k_{pj}\ge(2a-1)/h$ and $6(2a-1)\ge h$.

For exactly three predecessors denote their prices by $x\le y\le z$, ordering the **prices** independently of the order of the primes. Put $s=x+y+z$. Since $u_p/w_p$ is nondecreasing in the price,
\[
 w\sum k_{pj}=N(w)/h,\qquad
 N(w)=(x+w-1)(y+z)+(y+w-1)z.
\]
The actual increment equals $\Delta(w)=\min(w,w+s-2)$ with $w+s>2$. First,
\[
\begin{aligned}
 N(a)-(2a-1)(2s-3a)
 ={}&(x-a)(y-a)+(x-a)(z-a)+(y-a)(z-a)\\
 &+(1-a)(2(x-a)+(y-a))\ge0 .
\end{aligned}
\]
For $s\ge2$ this yields $N(a)\ge(2a-1)(4-3a)=ha$. For $s<2$,
\[
 a(2a-1)(2s-3a)-ah(a+s-2)=(2a-1)(4-5a)(2-s)\ge0.
\]
Thus $N(a)\ge h\Delta(a)$ in both cases. Write $N(w)=wT-B$ with $T=y+2z$ and $B=(1-x)(y+z)+(1-y)z\ge0$. If $s\ge2$ then $aN(w)-wN(a)=(w-a)B\ge0$. For $s<2$,
\[
 (a+s-2)N(w)-(w+s-2)N(a)=(w-a)(B-(2-s)T)\ge0,
\]
since $B-(2-s)T=(y+z-1)(y+z)+(x+z-1)z\ge0$. Hence $N(w)\ge h\Delta(w)$. Lean checks this case.

On the target use the following polynomial lower bound for the increment:
\[
 H_q=w y_q\left(\sum_{p\in C}u_p y_p-\sum_{p<j\in C}u_pu_j y_{pj}\right).
\]
With zero or one predecessor in $C$ the bound follows by monotonicity of the actual increment in the earlier load. With at least two predecessors in $C$ the earlier load is at least one, so the actual increment is $w$. The bracket is at most one by the two-term Bonferroni bound for the union of independent events of probabilities $u_p$. Thus $V=\sum_q V_q$ majorizes the canonical hinge at two and $H=\sum_q H_q$ minorizes the target hinge at one. All monomials are admissible.

## Reciprocal mean

Put $m=\sum_p w_pr_p$, $U=317/250>3-\sqrt3$, $c=(1/h-1)/2$ and $A=(1+1/h)/2=1+c$. For $m\ge3-\sqrt3$ use the earlier quadratic canonical-cap estimate from the [proof for prices from $16/25$](ProductHinge_RU.md). Henceforth suppose $m<3-\sqrt3$. For label $q$ define
\[
 B_q=\sum_Cu_pr_p,\quad P_q=\sum_Cw_pr_p,\quad
 T_q=\sum_{C\cup D}w_pr_p,\quad z_q=\sum_{p<q}w_pr_p.
\]
By $k_{pj}\le u_p w_j/h$ the canonical pairs from $C\times D$ cost at most $B_q(T_q-P_q)/h$. Internal pairs in $C$ are admissible. For these pairs
\[
 k_{pj}+u_pu_j\le (1/h+1)\min(u_pw_j,u_jw_p).
\]
The quantity entering $V_q-H_q$ is $k_{pj}+u_pu_j$. Symmetrize and add nonnegative diagonal terms to obtain
\[
 \mathcal R(V_q-H_q)
 \le w_qr_q B_q\big(T_q/h-1-cP_q\big).
 \tag{2}
\]
Indeed the contribution of internal pairs to the bracket before subtracting the linear term is at most $(1+1/h)P_q/2$, and $(T_q-P_q)/h+(1+1/h)P_q/2=T_q/h-cP_q$.

For $q\le M^{1/3}$ we have $P_q=T_q=z_q$ and $B_q\ge g z_q$. The Riemann-sum step is $w_qr_q=o(1)$ after replacing $y$ by $\max(y,\log M)$. Let $s=\sum_{p\le M^{1/3}}w_pr_p$ run over exterior labels. Every compatible predecessor of $q$ satisfies $x_p\le1/2$, so Mertens' theorem gives
\[
 T_q\le s+\log(3/2)+o(1).
 \tag{3}
\]
If any remainder in (2) is positive, then $T_q>h$ and $s>L=211/500$ for large $M$ because $\log(3/2)<d=811/2000$ and $h-d>L$. Otherwise the comparison is already proved.

On the first $t\le s$ units of mass, for $At<1$, the negative margin in (2) is at least
\[
 R(t)=g(t^2/2-At^3/3)+o(1).
\]
By $B_q\le P_q\le T_q\le z_q$ the positive cost in units of $w_qr_q$ is bounded by the maximum of $b(z_q/h-1)-cb^2$ subject to $0\le b\le z_q$. Integrating its positive part up to $U$ gives total cost at most
\[
 P=(1-h)^2/(6h)+A(U^3-1)/3-(U^2-1)/2+o(1).
\]
Here the maximum is zero for $z\le h$, equals $(z-h)^2/[2h(1-h)]$ for $h<z<1$ and equals $z(Az-1)$ for $z\ge1$.

Put $S=17/20$. For $s\ge S$ the reserve $R(S)$ strictly exceeds $P$ when the errors are omitted. For $s<S$ the whole early segment is nonpositive by $AS<1$. Other labels have cheap predecessors only for $x_p<1/3$ and therefore $B_q\le s$. For $L<s\le 1/2$ the total positive cost is bounded using (3) by
\[
 s(U-h)(1/2+d-h)/h+o(1).
\]
Here $U-h$ bounds the length of the positive part in $z$ and $1/2+d-h+o(1)$ bounds $T_q-h$. The concave function $R(s)/s$ exceeds $(U-h)(1/2+d-h)/h$ at both ends of $[L,1/2]$ and hence throughout the interval.

For $1/2\le s<S$ integrate the same parabolic maximum subject to $b\le s$. The cost divided by $s$ is at most
\[
 Q(s)=(U-h)^2/(2h)-(1-h)s(U-h)/(2h)+(1-h)^2s^2/(6h)+o(1).
\]
The vertex of the parabola reaches $s$ at $z=h+(1-h)s$, giving this formula. Without the error term $Q$ is decreasing on $[1/2,S]$. The function $R(s)/s$ is concave and at both endpoints exceeds $Q(1/2)$ with the errors omitted. The strict rational comparisons in all three cases are checked by `AdaptivePairs.lean`. Thus $\mathcal R(V-H)\le o(1)$.

## Transfer and the interval of prices

For (1) apply the [small-profile transfer](ProductHinge_RU.md). The conditional normalization $w'_p=\min(w_p/(1-s_0),1)$ of the exterior prices at capped small-profile load $s_0<1$ preserves the lower bound $a$ on each positive price. At high mass use the earlier quadratic minorant. At low mass use the admissible polynomial of degree at most three proved above. Its coefficients are bounded absolutely, and the exterior reciprocal mass before normalization is at most $(3-\sqrt3)/a$. The cited lemma restores small prime powers and transfers across the shift. The cutoff $y$ may be increased to $\max(y,\log M)$ since prices in the enlarged core are arbitrary.

For $t_0=0$ the comparison also holds if **all** positive prices lie in $[A_0,B_0]\subseteq[1/2,1]$ and
\[
 A_0\ge1/2+(6/25)(B_0-1/2).
\]
For $B_0>1/2$ write the price as a convex combination with coefficients $(1-\lambda)$ and $\lambda=2B_0-1$ of the price $1/2$ and a price in $[31/50,1]$, respectively. On every target row with fewer than two active prime occurrences counted with multiplicity all three hinges vanish. With at least two occurrences all three loads are at least one and the hinge at one is affine. On the source use convexity. The branch with prices $1/2$, including $B_0=1/2$, follows from the [two-spare-prime method](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md).
