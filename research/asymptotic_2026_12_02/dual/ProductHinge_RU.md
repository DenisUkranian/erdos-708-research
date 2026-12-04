# Hinge comparison for nonzero exterior prices between 16/25 and one

**Theorem.** Let $y=M^{o(1)}$, take $0\le w_p\le1$ for $p\le M$, and let every nonzero price on $p>y$ belong to $[16/25,1]$. Put $X(b)=\sum_{p\le M}w_pv_p(b)$. For every interval $I$ of $M$ positive integers and every $0\le t_0\le1$, uniformly over prices and shifts,
$$
\sum_{b=1}^M(t_0+X(b)-2)_+
\le \sum_{b\in I}(t_0+X(b)-1)_+ + o(M).
\tag{1}
$$
The reciprocal mass of active primes is unrestricted. For $t_0=0$ the difference of the two sums bounds the excess of the dual over $2|A|$ for every $A\subseteq[1,M]$. At fixed positive density $|A|/M$ the error is $o(|A|)$. Extending this to arbitrary dual optima requires handling prices outside the given range.

## Admissible monomials

Enlarge $y$ to $\max(y,\log M)$ and consider the active exterior primes $P$. Write $r_p=1/p$, $x_p=\log p/\log M$ and $W(B)=\sum_{p\in B}w_p$. For an admissible monomial $y_E(B)=1_{E\subseteq B}$ of cost $\sum_{p\in E}x_p\le1$ the reciprocal moment is $\mathcal R(y_E)=\prod_{p\in E}r_p$. Put $m=\sum_{p\in P}w_pr_p$, $U=317/250$ and $u=3-\sqrt3<U$.

For $m\ge u$ a quadratic count suffices. Choose an active subset of weighted mass $m'\in[u,u+o(1)]$. Independently retain each present label with probability equal to its price and let $N$ be the number retained. Concavity of the cap and the integer inequality $\min(N,2)\ge N-\binom N2/3$ give
$$
\min(W(B),2)\ge
\sum_{p\in P'}w_py_p(B)-\frac13\sum_{p<q\in P'}w_pw_q y_{pq}(B).
$$
By the count for single labels and the upper bound for pairs, the canonical mean is at least $m'-(m')^2/6-o(1)=1-o(1)$. Then $\min(X+t_0,1)\le1$ and domination by the total target valuation give (1). On a conditional slice the same calculation yields admissible $H=W-1$ and $V=W$ minus the displayed cap minorant after dropping inadmissible pairs. These satisfy $\mathcal R(V-H)\le o(1)$.

## One coefficient for both comparisons

Now assume $m<u$. Write
$$
a=16/25,\qquad v=2-1/a=7/16,\qquad h=3av=21/25,\qquad g=(2a-1)/a^2=175/256.
$$
Order labels by increasing prime. For label $q$ of price $w=w_q$ consider compatible predecessors $p<q$ with $x_p+x_q\le1$. Call the predecessors $C$ satisfying $2x_p+x_q\le1$ cheap and let $D$ denote the rest. An admissible mask with $q$ contains at most one label in $D$.

For each such predecessor define $u_p=1-(1-w_p)/w$. We have $v\le u_p\le w_p$ and $u_p\ge g w_p$. The latter follows from
$$
u_p/w_p\ge 1/a+(1-1/a)/w_p\ge 1/a+(1-1/a)/a.
$$
For a predecessor pair put $k_{pj}=\max(u_pu_j,1/3)$. We have $k_{pj}\le u_pw_j/h$ and $k_{pj}\le u_jw_p/h$ since $h\le1$, $u_j\le w_j$ and $u_pw_j\ge va=h/3$.

On the source take as the upper increment polynomial $w\sum k_{pj}y_{qpj}$ summed over predecessor pairs admissible together with $q$. A threshold-two increment is zero with at most one predecessor. With two it is $w(u_p+u_j-1)_+\le w u_pu_j$. With three or more predecessors each triple gives three coefficients of at least $1/3$, paying for the whole increment, which is at most $w$.

On the target take the lower increment polynomial
$$
w y_q\left(\sum_{p\in C}u_p y_p-\sum_{p<j,\ p,j\in C}u_pu_jy_{pj}\right).
$$
With zero or one predecessor from $C$ use monotonicity of the true increment in the remaining predecessor load. With at least two cheap predecessors the threshold-one increment is $w$, and two-term Bonferroni for independent events of probabilities $u_p$ bounds the bracket by one. Summing over $q$ gives a majorant $V\ge(W-2)_+$ on admissible masks and a minorant $H\le(W-1)_+$ on all masks. Their degree is at most three and the coefficients are absolutely bounded.

## Mean bound on an arbitrary shift

Put
$$
 B_q=\sum_C u_pr_p,\qquad P_q=\sum_C w_pr_p,\qquad
 T_q=\sum_{C\cup D}w_pr_p,\qquad z_q=\sum_{p<q}w_pr_p.
$$
A canonical predecessor pair contains at least one label in $C$. Charge $u_pw_j/h$ to pairs $C\times D$. For pairs within $C$ symmetrize the same bound using coefficient $1/2$. Target pairs within $C$ contribute $u_pu_j\le (u_pw_j+u_jw_p)/2$. Diagonals and incompatible pairs may be added in the numerical upper bound since all coefficients being added are nonnegative. We obtain
$$
 \mathcal R(V_q-H_q)
 \le w r_q B_q\left(\frac{T_q}{h}-1-cP_q\right),
 \qquad c=\frac{1/h-1}{2}.
 \tag{2}
$$
Here $B_q\le P_q\le T_q\le z_q$. For $q\le M^{1/3}$ all predecessors are cheap, $P_q=T_q=z_q$ and $g z_q\le B_q\le z_q$.

The positive part of the right side of (2) in units of $w r_q$ is bounded by the maximum of $b(z_q/h-1)-c b^2$ for $0\le b\le z_q$. It equals zero for $z_q\le h$, equals $(z_q-h)^2/[2h(1-h)]$ for $h<z_q<1$ and equals $z_q(Az_q-1)$ for $z_q\ge1$, where $A=(1+1/h)/2$. This follows from the vertex of the parabola $(z_q-h)/(1-h)$. The Riemann sum has step $w_qr_q=o(1)$, hence the positive contribution is at most
$$
 P=\frac{(1-h)^2}{6h}+A\frac{U^3-1}{3}-\frac{U^2-1}{2}+o(1).
$$
If all contributions in (2) are nonpositive we are done. Otherwise some label satisfies $T_q>h$. Its compatible predecessors have cost at most $1/2$. By Mertens the mass $s$ of labels of cost up to $1/3$ exceeds $h-\log(3/2)-o(1)$ and hence $L=217/500$ for sufficiently large $M$. The strict comparison follows from $\log(3/2)<811/2000$ by the first six terms of the exponential series.

On the initial segment $0\le z_q\le t$, for $t\le s$ and $At<1$ the saving in (2) is at least
$$
 R(t)=g\int_0^t z(1-Az)\,dz
     =g(t^2/2-A t^3/3),
$$
up to $o(1)$. This part was excluded from the positive contribution. Put $S=7/10$. If $s\ge S$, the margin $R(S)>P$ finishes the bound.

It remains to treat $L<s<S$. All labels of cost at most $1/3$ make nonpositive contributions since $As<1$. For the other labels the cheap predecessors have cost at most $1/3$, giving $B_q\le s$. Integrate the same parabola's maximum over $0\le b\le s$. Its vertex reaches $s$ at $z=h+(1-h)s<1<U$, so the positive cost is bounded by
$$
 P(s)=\frac{s(U-h)^2}{2h}-\frac{(1-h)s^2(U-h)}{2h}+\frac{(1-h)^2s^3}{6h}+o(1).
$$
On $[L,S]$ the function $P(s)/s$ decreases since $s\le1$ and $U>1$. Concavity of $R(s)/s=g(s/2-A s^2/3)$ puts its minimum at an endpoint. Both endpoints give strictly more than $P(L)/L$. Thus $R(s)>P(s)$ with a uniform margin since $s\ge L>0$. The file `ProductBudget.lean` checks the rational inequalities in Lean, proving $\mathcal R(V-H)\le o(1)$.

## Restoring the small primes

When the initial exterior mass is small, $m<u$, the total exterior reciprocal mass is bounded by $u/a$. Replace exterior valuations by first-occurrence indicators and temporarily truncate small valuations at a fixed level. This lowers the target penalty and costs $o(M)$ on the canonical interval when the truncation is removed, as in the [transfer lemma](ReciprocalMass.md).

Denote the core price including $t_0$ by $S$ and set $s=\min(S,1)$. Extract the common term $(S-1)_+=S-s$ exactly on the right and as an upper bound on the left. The sum of $S$ on the target dominates its canonical sum, and the means of bounded $s$ differ by $o(1)$ by the same lemma. When $s=1$ the linear polynomial $W$ majorizes the source and equals the target. For $s<1$ normalize exterior prices to $w'_p=\min(w_p/(1-s),1)$. Nonzero normalized prices remain in $[a,1]$. For $b_p=(w_p-(1-s))_+$ the target satisfies
$$
(s+W-1)_+=\sum_p b_p y_p+(1-s)\left(\sum_p w'_p y_p-1\right)_+.
$$
The corresponding threshold-two formula gives a source upper bound because $1+(1-s)\ge2(1-s)$. Apply the comparison to $w'_p$ on each profile. The polynomials have bounded coefficients and use only moduli $\le M$. The small-profile lemma transfers their reciprocal moments to the source and target means with loss $o(1)$. Removing the truncation gives (1).

## Mixed prices above one half

At $t_0=0$ the same comparison holds when nonzero prices belong to $[A,B]\subseteq[1/2,1]$ and $7B+9\le25A$. For example, prices in $[0.57,0.75]$ may be used simultaneously.

For $B>1/2$ set $\lambda=2B-1$. Decompose each price as $w=(1-\lambda)/2+\lambda w'$ with $16/25\le w'\le1$, keeping both price vectors zero on the old zeros. With at most one positive occurrence, counted with multiplicity, both target hinges vanish. With at least two, both loads are at least one and the target hinge is affine. Use convexity of the source hinge at two and add the two bounds. The branch at price $1/2$ follows from the [two-spare-prime theorem](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md), including $B=1/2$.

The ordered charging uses the geometry of products from the [binary-price proof](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/cofactor_flow_2026_11_26/MIXED_BINARY_PRICES.md). The coefficient $\max(u_pu_j,1/3)$ controls both hinges simultaneously.
