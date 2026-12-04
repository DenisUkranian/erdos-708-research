# Mixed prices and the exact defect in the two-spare-prime argument

Write $J=[1,M]$. Let $I$ be any interval of $M$ positive integers, $X(n)=\sum_{p\le M}w_p v_p(n)$ and $0\le w_p\le1$. For $z\ge2$ put
$$
 D_z=\sum_{z<p<r<q,\;prq\le M}\frac{\min\{w_q,(w_p+w_r-1)_+\}}{prq}.
$$
If $y=M^{o(1)}$, then
$$
 \sum_{a\in J}(t_0+X(a)-2)_+
 \le \sum_{b\in I}(t_0+X(b)-1)_+ +MD_y+o(M)
 \qquad(0\le t_0\le1).
$$
In particular $D_y=o(1)$ suffices for the asymptotic comparison. We refine the [two-spare-prime argument](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) by tracking its uncovered levels.

Fix $j$ and $Y=M^{1/j}$, so $y\le Y$ for sufficiently large $M$. For exterior primes $>Y$ retain first occurrences. For bounded caps the error in any interval is $o_j(M)$ by $\sum_{p>Y}1/p^2+\pi(M)/M=o(1)$. Denote the exterior price sum by $W$ and the small-prime price including $t_0$ by $s$. When $s<1$ put $h=1-s$. After transferring the common core and the linear mean, the cap comparison follows by comparing $(W-h-1)_+$ on the source with $(W-h)_+$ on the target. In the case $s\ge1$ the small canonical price already covers the target cap at one. The bounded core and the linear exterior mean on $s<1$ transfer on quotient intervals as in the cited proof. Adding $t_0$ affects only the bounded function of the small profile. To recover the full hinges from the two caps use termwise domination of the full linear load on the shifted interval.

The hinge increment for the next label $q$ is the integral over $z\in(0,w_q]$ of the indicator that the preceding load $V$ exceeds $u+1$ on the source or $u$ on the target, where $u=h-z$. For $u<0$ the target passes automatically. At $u\ge0$ apply the two-spare argument whenever deleting the two largest preceding prime divisors of positive price $p<r<q$ still leaves the canonical load above $u$. Its shortest increasing prefix crossing $u$ then leaves at least two primes larger than its maximum. Counting on the source requires a composite residual factor with primes exceeding this maximum. The lower linear-sieve bound on the shift pays at least that count with total error $o(M)$ under the successive limits. The target classes are disjoint by the unique first prefix and the smooth part of the quotient. This step of the earlier proof is independent of the sizes of their prices.

At $V>u+1$ with $u\ge0$ there must be two positive predecessors by $w_p\le1$. An uncovered contribution requires
$$
 V-w_p-w_r\le u<V-1 .
$$
Its intersection with the integration interval has length at most $\min(w_q,(w_p+w_r-1)_+)$. A fixed $p,r,q$ can affect only the at most $M/(prq)$ canonical multiples of $prq$. Summing over admissible triples bounds the full defect by $MD_Y\le MD_y$ independently of $j$. The remaining error goes to zero for $j\to\infty$ after taking $M$ large.

**Mixed band.** It suffices that $w_p+w_r\le1$ for all $y<p<r<q$ satisfying $w_q>0$ and $prq\le M$. For example, for every fixed $c\in[0,1/2]$ we may use
$$
 \begin{array}{c|c}
 p\le y&[0,1]\\
 y<p\le M^{1/3}&[0,c]\\
 M^{1/3}<p\le M^{1/2}&[0,1-c]\\
 M^{1/2}<p\le M&[0,1].
 \end{array}
$$
Each admissible ordered triple satisfies $p\le M^{1/3}$ and $r\le M^{1/2}$, giving the required sign. More generally the sufficient bound compares each $r$ only with active $p\le\min(r,M/r^2)$. Several price bands may therefore alternate. The reciprocal mass of the support and the number of admissible factors are unrestricted.
