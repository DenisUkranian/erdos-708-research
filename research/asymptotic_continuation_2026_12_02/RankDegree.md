# A minimum degree barrier at feasible rank five

Use nine labels of equal cost $1/5$ and equal price $1/2$, with $d=1$. The feasible masks are exactly the masks of size at most five. A common feasible-monomial certificate for this geometry must have degree at least four.

Suppose there were a certificate of degree at most three. Both bounds are zero on the empty mask, on singletons, and on pairs, so the constant, linear, and quadratic coefficients are zero. Average the polynomial over all permutations of the labels. This preserves the inequalities and the degree. The new polynomial has a common coefficient $a$ on each triple and value $a\binom{k}{3}$ on a mask of size $k$.

At a five-label mask the required source hinge is $1/2$, so $10a\ge1/2$. At the full nine-label mask the polynomial is at least $84/20=21/5$ whereas the target hinge is $7/2$. This is a contradiction. The same calculation for any universe with at most eight labels works with $a=1/20$: on each feasible mask it pays the source hinge, and on each target mask its value is bounded above by the target hinge. Thus nine is the first obstruction in this equal-cost, equal-price family. The [rank-five certificate](FiveRank.md) supplies a higher-degree polynomial on the nine-label example.

RankDegree.lean independently checks the scalar comparisons.
