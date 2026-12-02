# The exact-one-root strategy needs early losses

For the two-hinge comparison, order the labels by increasing cost and telescope
the target hinge. The marginal at a root q is
$$
 F_q(V)=(V+w_q-1)_+-(V-1)_+,
$$
where V is the total price of q's predecessors. A sufficient local strategy
would supply a lower polynomial for each F_q that is exact whenever the
predecessor mask fits one additional q-sized label and nonnegative on every
feasible predecessor mask. On a feasible source row every root except the last
has such a spare, so the total loss would be at most the last root price. This
strategy has an exact obstruction.

Give q and six predecessors all cost 1/5 and price 1/2. If N predecessors
are present, F_q(N/2) equals 0 for N=0,1 and 1/2 for N≥2. Rooted feasible
monomials have degree at most four in the predecessors. The extra-spare
condition holds through predecessor rank three. Average any proposed
polynomial over all permutations of the six identical predecessors.
The symmetrized polynomial is a linear combination of $\binom{N}{j}$ for
$0\le j\le4$, with value zero at ranks zero and one because these
ranks have zero marginal and belong to the nonnegativity domain.

Let a,b,c be its respective values at ranks 2,3,4. The binomial coefficients
of orders two through four are a, b−3a, c−4b+6a, so its value at rank 6 is
45a−40b+15c. The target bound demands b≤1/2 and 45a−40b+15c≤1/2. Source-side
nonnegativity demands c≥0. Thus a≤41/90. The loss on the feasible two-label
prefix is at least 2/45, despite the extra spare. In the exact strategy
a=1/2 would force the rank-six value to be at least 5/2.

More generally the same strategy fails with q and its predecessors of cost
1/(2m+1) and price 1/m for every even m≥2, provided enough predecessor labels
are present in the universe. Here the marginal on a mask of rank N equals
$ m^{-1}\mathbf 1_{N\ge m} $, the allowed polynomial degree is 2m, and
the exactness requirement determines all coefficients up to order 2m−1.
The complete interpolation of the step has order-2m coefficient
$m^{-1}(-1)^m\binom{2m-1}{m-1}$, by the alternating binomial sum.
Consequently the contribution of the lower degrees at rank 2m is
$m^{-1}(1-\binom{2m-1}{m-1})<0$. Nonnegativity at rank 2m therefore
requires a strictly positive leading coefficient. The polynomial exceeds
the target constant 1/m for a sufficiently large N.

An unrestricted simultaneous hinge certificate can account for losses
jointly across roots, so these examples do not refute that conjecture. They
show that repairing the final root while insisting on exact nonfinal root
payment cannot be done with independent lower polynomials of the indicated
kind. The rational inequality for the six-label example is checked in
Lean 4.30.0 in `RootInterpolationObstruction.lean`.
