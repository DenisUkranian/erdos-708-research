# Mixed rank eight with bounded light prices and expensive heavy labels

**Theorem.** Give every label cost $x_i\in(1/9,1]$ and price $w_i\in[0,1]$. Partition the labels into lights with $w_i\le1/3$ and heavies with $x_i>1/3$. The heavy prices can be arbitrary. There is a polynomial supported on nonempty masks of cost at most one that satisfies
$$
G(B)\le(W(B)-1)_+\quad\text{for all }B,qquad
G(B)\ge(W(B)-2)_+\quad\text{if }x(B)\le1.
$$
Here $W(B)$ is the sum of prices on $B$. Every feasible mask has rank at most eight.

## Construction and target bound

Use [the rank-eight light certificate](ThirdCapEight.md) on the light coordinates, writing it as $G_L$. Fix a heavy $q$ with price $t$. When $q$ is present, write $V_j$ for the present light labels with $jx_i+x_q\le1$, for $j=2,3$. Define
$$
F_t(v)=(v+t-1)_+-(v-1)_+,qquad
u_i=F_t(w_i)/t\quad(t>0).
$$
The heavy contribution is $3S_q/4+Q_q/4$, where
$$
S_q=\frac{t}{3}\left(2\sum_{i\in V_2}u_i-
     \sum_{\{i,j\}\subseteq V_2}u_i u_j\right),\qquad
Q_q=\frac{6-m}{12}\sum_{\{i,j\}\subseteq V_3} F_t(w_i+w_j),\qquad m=|V_3|.
$$
Both are zero when $q$ is absent or $t=0$. In $S_q$ at most two admissible light factors accompany the heavy. In $Q_q$ at most three accompany it after expanding the cardinality multiplier. Thus all its monomials fit the budget.

Let $L$ denote the load of all lights in the mask. By the rootwise bound in [FiveRank.md](FiveRank.md), $S_q\le F_t(L)$. For $m\le6$, monotonicity of $F_t$ and $(6-m)\binom m2\le12$ give $Q_q\le F_t(L)$. For $m>6$, $Q_q\le0$. Sum the heavy contributions, each at most $F_t(L)$, and use that $F_t$ is nonnegative and nondecreasing. In any ordering of the heavies, replacing $L$ by the running load of the lights and earlier heavies can only increase each increment. The resulting sum telescopes to $(W-1)_+-(L-1)_+$. Adding $G_L\le(L-1)_+$ proves the target bound.

## Source bound

A feasible source includes zero, one, or two heavies. A heavy sees at most five lights, since $x_q>1/3$, so $Q_q$ is nonnegative. Also $0\le u_i\le w_i\le1/3$. If $k=|V_2|$, then $\sum_{i<j}u_i u_j\le(k-1)\sum_i u_i/6$ for $k\ge1$. Consequently
$$
\frac34S_q\ge\left(\frac12-\frac{k-1}{24}\right)
  \sum_{i\in V_2}(w_i+t-1)_+ .
\tag{1}
$$
In particular all contributions are nonnegative on a feasible source, including $G_L$ on its feasible light projection. The source bound with no heavy follows from the light certificate.

With two heavies, at most two lights can be present. Each heavy sees every present light in $V_2$, since the other heavy costs more than $1/3$ and the total light cost is less than $1/3$. If there are two lights then each also sees both in $V_3$. Indeed $x_i<R-4/9$ for either light, where $R=1-x_q<2/3$, since the other heavy and light cost more than $1/3$ and $1/9$. Then $3x_i<R$. Let the heavy prices be $t,s$ and suppose $\Delta=L+t+s-2>0$. With one light, (1) gives at least $\tfrac12(2L+t+s-2)\ge\Delta$, as $t+s\le2$. With two lights the sum of all four singleton hinges is at least $2\Delta$, so (1) pays $11\Delta/12$. Since $L\le2/3$, $F_t(L)=(L+t-1)_+\ge\Delta$ and likewise for $s$. The pair contributions pay at least $\Delta/6$. With zero lights the source hinge is zero.

With one heavy of price $t$, there are at most five lights. For up to three lights the source hinge is zero. With four lights, each is in $V_2$: its cost is less than $R-1/3<R/2$ because three other lights cost more than $1/9$ each. Equation (1) gives $3S_q/4\ge(3/8)(L+4t-4)_+$. For $\Delta=L+t-2>0$, we have $L\le4/3$ and $t>2/3$, so
$$
\tfrac38(L+4t-4)-(L+t-2)=\tfrac12 t+\tfrac12-\tfrac58L\ge0 .
$$

Finally, suppose there are five lights in increasing cost order, with costs $a_1,\ldots,a_5$. All are in $V_2$ as in the four-light case. The first three are in $V_3$, since $3a_3\le a_3+a_4+a_5<R$. Also $a_4<1/6$ and $a_5<2/9$, by counting the first three or four costs larger than $1/9$. Thus every predecessor is eligible at the fourth and fifth roots in the light proof, since $4a_4+a_5<1$. In its five-label baseline, every quadruple occurs once in the two last roots. Its coefficient is at least $7/40$, as there is at most one extra light price in the bracket. The guarded selector in the light proof has seven-label anchors. Therefore convexity of the positive part gives
$$
G_L\ge\frac7{40}\sum_{|D|=4}(W(D)-1)_+
       \ge\frac7{10}(L-5/4)_+ .
$$
Equation (1) gives $3S_q/4\ge\tfrac13(L+5t-5)_+$. To bound the pairs use $m=|V_3|\in\{3,4,5\}$. The average pair load in $V_3$ is at least
$$
\frac2m\left(L-\frac{5-m}{3}\right)
=\frac23-\frac2m(5/3-L)\ge\frac{2L}{3}-\frac49.
$$
Pair loads are at most $2/3$, so their $F_t$ values are ordinary positive parts and Jensen's inequality applies. Since $(6-m)\binom m2\ge9$ for $m\in\{3,4,5\}$, it follows that $Q_q/4\ge(3/16)(2L/3+t-13/9)_+$. Adding the three bounds and taking $39/80$ of the nonnegative singleton bound gives
$$
G\ge\frac7{10}(L-5/4)+\frac{39}{80}\cdot\frac13(L+5t-5)
         +\frac3{16}(2L/3+t-13/9)
=\frac{79}{80}L+t-\frac{47}{24}.
$$
This exceeds $L+t-2$ by at least $1/48$ for $L\le5/3$. Nonnegativity gives the source hinge when $L+t\le2$. The scalar comparisons are checked in [CubicHeavyThirdLight.lean](CubicHeavyThirdLight.lean).

## Arithmetic application without a small-prime core

Let $A\subseteq[2,M]$, let $I$ have $M$ consecutive positive integers, and let $w$ be a dual price vector supported on $p>M^{1/9}$, with $w_p\le1/3$ throughout $M^{1/9}<p\le M^{1/3}$. Prices above $M^{1/3}$ are arbitrary in $[0,1]$. This class has the shift-uniform estimate
$$
\Phi_A(w)
=\sum_{a\in A}\sum_{p\le M}w_pv_p(a)
  -\sum_{v\in I}\left(\sum_{p\le M}w_pv_p(v)-1\right)_+
\le 2|A|+O(M/\log M).
$$

Apply the theorem to $x_p=\log p/\log M$ and presence load $W(v)=\sum_{p\mid v}w_p$. In the canonical interval $J=[1,M]$ the masks of present primes are feasible. If $D$ is a feasible nonempty subset of primes, its coefficient in $G$ is at most $|D|2^{|D|-1}$ in absolute value, by Möbius inversion and $0\le G(E)\le |E|$ for every $E\subseteq D$. The indicator monomial for $D$ is divisibility by $\prod_{p\in D}p$, whose counts on $J$ and $I$ differ by at most one.

For fixed $1\le k\le8$, write a squarefree product of $k$ primes as $\ell p$, with $p$ the largest prime. Only $\ell\le M^{8/9}$ can contribute. The number of possible $p\le M/\ell$ is $O(M/(\ell\log M))$ since $M/\ell\ge M^{1/9}$. The sum of $1/\ell$ over products of $k-1$ distinct primes in $(M^{1/9},M]$ is bounded using Mertens' theorem, which gives a bounded reciprocal sum on that band. Hence the number of admissible nonempty monomials is $O(M/\log M)$ in total, and
$$
\sum_{v\in J}(W(v)-2)_+
\le \sum_{v\in J}G(v)
\le \sum_{v\in I}G(v)+O(M/\log M)
\le \sum_{v\in I}(W(v)-1)_++O(M/\log M).
$$
Replacing actual valuations by presence loses at most
$M\sum_{p>M^{1/9}}1/[p(p-1)]=O(M^{8/9})$ in the source and decreases the target penalty. The bound for $\Phi_A$ follows by summing $W(a)\le2+(W(a)-2)_+$ over the sources.

The theorem has threshold one. The normalization in [MixedRankSix.md](MixedRankSix.md) gives threshold $d>0$ when the light prices are at most $d/3$. The stated arithmetic class takes zero prices on the small-prime core.
