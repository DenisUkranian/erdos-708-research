# A common hinge certificate through rank seven above the one-half floor

Suppose every feasible mask has rank at most seven, where feasibility means
that its positive additive costs sum to at most one. Suppose all nonzero
prices belong to $[1/2,1]$. For every $0\le d\le1$ there is one feasible-monomial
polynomial which is at most $(W-d)_+$ on every target mask and at least
$(W-d-1)_+$ on every feasible source mask. Both boundary parities can
occur at the same last label.

Delete zero-price labels and labels with cost greater than one. Such labels do not affect the source requirement, and deleting them can only decrease the target hinge. The normalization in FiveRank reduces $d>0$ to
one using prices $\min(w_i/d,1)$, which remain in $[1/2,1]$. For $d=0$ use
the linear load. At threshold one, independently round prices to $1/2$
or $1$ preserving their means. On every mask the expected target hinge is
unchanged, since on masks of rank at least two it is linear throughout
the box and on smaller masks it vanishes. The source hinge is convex.
Averaging the resulting corner polynomials therefore suffices.

## Two rooted polynomial charges

Keep the increasing-cost order. At a root $q$ use earlier labels in
$C_s=\{p<q:s x_p+x_q\le1\}$ for $s=2$ or $3$. A charge is zero when the
root is absent.

For a price-one root let $N=|B\cap C_2|$. Use the charge
$$
 (12N-4\binom N2)/24=N(7-N)/12.
$$
The rooted monomials fit the budget. For $N=0,1$ the charge is $0,1/2$,
respectively, and the actual marginal is at least that much. For $N\ge2$
the actual marginal is one already on this candidate subset, and
$N(7-N)\le12$ because $(N-3)(N-4)\ge0$ on integers. This charge is
nonnegative when $N\le6$.

At a half-price root, let $h,l$ count the unit and half prices in
$B\cap C_3$. In units of $1/24$ take the polynomial
$$
 6h+4\binom l2-2\binom h2-3\binom l3
           -h\binom l2-l\binom h2 .
$$
All monomials expand into the root and at most three predecessors in
$C_3$, hence are feasible. The actual marginal on this candidate subset
is zero if $h=0$ and $l\le1$, and is $1/2$ otherwise. The displayed
polynomial in integer units does not increase when $h\ge3$ increases:
its forward difference is $6-2h-\binom l2-lh\le0$.
It also does not increase when $l\ge4$ increases: its forward difference
is $(4-h)l-3\binom l2-\binom h2\le0$. Clamping $h$ at 3 and $l$ at 4
preserves the actual marginal. Lean checks the resulting target bound
on this $4$ by $5$ grid and the nonnegativity bound for all $h+l\le6$.

Thus the total baseline $P$ is a sum of minorants for the actual marginal
of each root and its slack from the target hinge is nondecreasing along
cost-ordered prefixes. Each root charge is nonnegative on source
ranks up to seven.

## Exact source check through rank six

For a feasible source mask of rank $m$, consider the root of one-based
index $j$. If an earlier label is excluded from $C_s$, its cost is
strictly above $(1-x_q)/s$. All $m-j$ later labels cost at least as much
as any excluded predecessor. At most $s-1$ non-root labels in the mask
have cost strictly above this threshold. Thus each $C_s$ contains
at least
$$
 \max\{0,j-1-\max(0,s-1-(m-j))\}
$$
predecessors. Both candidate sets are initial segments of the
predecessors and $C_3\subseteq C_2$. For rank six the first four roots
see all predecessors in $C_3$, and both final roots see at least three
predecessors in $C_3$.

For each of the $127$ assignments of corner prices on ranks zero
through six, the finite check minimizes the individual root charge
over the resulting allowed segment lengths. Summing these minimal
charges still pays $(W-2)_+$ in every case. Since a true source pattern
is among the checked patterns, this proves the uniform source bound
for these ranks. The three finite grids are proved by exact reduction
in [HalfFloorSeven.lean](HalfFloorSeven.lean).

## Recovering first-six slack on rank seven

For each six-label set $D$ such that $1-x(D)\ge\max_{i\in D}x_i$, add a
guarded first-six prefix selector with nonnegative coefficient
$(W(D)-1)_+-P(D)$. Use the residual lower-emptiness polynomial in
[ParityHinge](ParityHinge.md) on labels skipped before the last member of
$D$. The guard ensures the combined monomials fit. False prefix payments
are nonpositive, and the sole possible true prefix payment is at most
the available target slack, by its monotonicity along prefixes.
Hence there is still a single target minorant.

On any feasible source mask of rank at most seven, a false six-prefix
can skip at most one present label and the residual lower-emptiness
polynomial is zero on a feasible singleton. Thus no negative payment
arises. At rank seven the true first six labels pass the guard using the
last label. Their target hinge is paid in full. The remaining last root
has a nonnegative baseline charge. Since its price is at most one, the
full prefix hinge is already enough for the source hinge of the whole
mask. This completes the proof.

This is a finite price-range result. At fixed positive density it
transfers to the corresponding external-prime slices when all positive
normalized external prices are at least one half and
$p>M^{1/8}$. The usual compatible moment transfer is required.
The arbitrary-price problem and the lower exponent ranges are
unresolved by this proof.
