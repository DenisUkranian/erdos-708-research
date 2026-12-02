# A rank-eight certificate for prices at most one third

Assume every feasible mask has cardinality at most eight and all prices lie in $[0,1/3]$. Then one admissibly supported polynomial is below $(W-1)_+$ on every mask and above $(W-2)_+$ on every feasible mask. Costs are arbitrary in this range of feasible ranks.

## A rooted increment with weighted damping

Use cost-ascending order. For a root $q$ of price $w$, define $S$ to be the present predecessors $p$ with $4x_p+x_q\le1$. Set $V=W(S)$ and $F_q(u)=(u+w-1)_+-(u-1)_+$. For each triple $D$ of $S$ put $v_D=F_q(W(D))=(W(D)+w-1)_+$, using $W(D)\le1$. If the root is present give it the charge
$$
P_q(B)=\sum_{\substack{D\subseteq S\\|D|=3}}
  \left[\frac14-\frac9{40}(V-W(D))\right]v_D .
$$
It is zero without the root. This is polynomial because the bracket uses only the additional first-power inclusion sum. Monomials contain the root and at most four eligible predecessors.

We show $P_q(B)\le F_q(V)$. Fix $V$ and replace negative bracket factors by zero for this estimate. For a fixed triple, its contribution then is the product of two nonnegative, nondecreasing, convex functions of $W(D)$, hence convex in that argument. The sum of these contributions is convex in the full vector of predecessor prices. At fixed sum $V$ it is maximized by prices all at endpoints zero or one third except perhaps one: if two coordinates lie strictly between endpoints, vary them in opposite directions and move to an endpoint preserving or increasing the sum of contributions. Repeat.

Write $3V=k+s$ for integer $k$ and $0\le s<1$. On a maximizing vector there are $k$ saturated coordinates and one partial coordinate of price $s/3$. Any triple with a zero coordinate has score zero. If $V<1$ there is at most one contributing triple and its coefficient is at most $1/4$, giving the required bound. For $V\ge1$, the full target increment $F_q(V)$ is $w$. A triple of three saturated coordinates has score $w$. A triple with two saturated coordinates and the partial coordinate has score $(w-(1-s)/3)_+\le s w$. Their bracket factors after replacing negatives by zero are $(19-3k-3s)_+/40$ and $(16-3k)_+/40$, respectively. Thus the claimed upper bound follows from
$$
\binom{k}{3}(19-3k-3s)_+
     +s\binom{k}{2}(16-3k)_+\le40 .
$$
For $k=3,4,5$ the left sides simplify to $10+18s$, $28+12s$, and $40-20s$, respectively. For $k=6$ the value is at most 20, and for $k\ge7$ it is zero. Therefore $P=\sum_q P_q$ is a target minorant with nondecreasing slack along prefixes.

## Source masks through rank seven

No negative bracket can occur with at most six eligible predecessors, because the contribution besides a triple has price at most one. Through rank six the source hinge is zero, so nonnegativity suffices. In a feasible rank-seven mask the last four roots each see the first three labels as eligible. Indeed, for any of these roots at least four other labels cost at least the third smallest cost, and the whole cost is at most one.

On a rank-seven mask with source hinge $L>0$, every quadruple has total price at least $W-1$, by deleting three prices of at most one third. Thus each triple score used at those four roots is at least $L$. For $3\le n\le6$ eligible predecessors, its bracket is at least $(19-3n)/40$, because the extra price beyond the triple is at most $(n-3)/3$. The minimum of $\binom{n}{3}(19-3n)/40$ over these four counts is $1/4$. The four roots together pay at least $L$.

## Rank eight and the terminal loss

Add the guarded first-seven slack selector from AboveHalfSix.md with seven-set anchors in place of five-set anchors. For each seven-set $D$ with $x(D)+\max x_i\le1$, add
$$
[(W(D)-1)_+-P(D)]y_D H_{1-x(D)}(B\cap E_D),
$$
where $E_D$ consists of the earlier skipped labels. The same monotone-slack argument proves the target bound. On a feasible rank-eight mask, the first-seven prefix passes the guard and all false terms vanish because each skips at most one label. The value equals the full target hinge of the first seven labels plus the last-root charge. For feasible rank below eight, there is no negative term and the earlier proof applies.

A negative last-root term requires $V-W(D)>10/9$ and positive score, hence $W(D)>1-w\ge2/3$. In particular the first-seven load exceeds $16/9$. For its magnitude set $\delta=1-W(D)\in[0,w]$. Since $V\le7/3$, the magnitude is bounded by
$$
\left(\frac1{20}+\frac9{40}\delta\right)
  \left(\frac13-\delta\right)\le\frac5{288}.
$$
This follows by completing the square about $\delta=1/18$. There are at most 35 triples, giving total negative cost at most $175/288$, less than both $2/3$ and $7/9$. If the source hinge is positive, dropping the last label leaves a surplus of at least $1-w\ge2/3$ between the first-seven target hinge and the source hinge. If the source hinge is zero but there is any negative last-root term, the first-seven hinge exceeds $7/9$. Both reserves cover the possible negative cost. If there is no negative term the usual deletion argument applies.

ThirdCapEight.lean checks the scalar branch inequalities, the minimum source multipliers and the terminal square-completion bound. The convex maximization, polynomial support and selector arguments are the written proof above. The price cap is essential to the stated construction.
