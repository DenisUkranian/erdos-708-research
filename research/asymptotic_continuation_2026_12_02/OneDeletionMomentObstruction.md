# Factorized compatible moments do not ensure a one-deletion coupling

A mask is feasible if the sum of its label costs is at most one. For laws $X$ and $Y$ on masks, call an inclusion moment compatible if its indexing subset $D$ is feasible. An approximate one-deletion coupling would satisfy $|X\setminus Y|\le1$ outside a set of small probability.

**Proposition.** For every pair of integers $m\ge4,\ \ell\ge2$, there are $m+\ell$ labels of costs $3/10$ and $7/10$ and laws $X,Y$ such that:

- $X$ is supported on feasible masks.
- The two laws have the same compatible inclusion moments, all equal to the product of the corresponding singleton marginals.
- Every coupling violates $|X\setminus Y|\le1$ with probability at least $\binom m3/(4m^3)$.

The obstruction tends to $1/24$ as both singleton marginals tend to zero.

## Construction

Use $m$ small labels of cost $3/10$ and $\ell$ big labels of cost $7/10$. A mask of type $(s,l)$ has $s$ small and $l$ big labels. Within each type distribute the probability uniformly. Write
$$
e_2=\binom m2/m^2,\qquad e_3=\binom m3/m^3,\qquad
\kappa=1-2e_2+3e_3,\qquad t=e_3/4.
$$
Use the following type probabilities.

| Type | Source probability | Target probability |
| --- | --- | --- |
| $(0,0)$ | $e_2-e_3$ | $e_2-e_3+t$ |
| $(2,0)$ | $e_2-3e_3$ | $e_2-3e_3+6t$ |
| $(3,0)$ | $e_3$ | $0$ |
| $(1,1)$ | $\kappa$ | $\kappa-8t$ |
| $(4,0)$ | $0$ | $t$ |
| $(1,2)$ | $0$ | $4t$ |

The source probabilities sum to one by the definition of $\kappa$, and the target changes sum to zero. The table is nonnegative since $e_2-3e_3=(m-1)/m^2$ and $\kappa-8t=1/m+e_3$. All occupied source types are feasible. Every nonempty source mask contains at least two labels.

The compatible moments concern the empty mask, small singletons, big singletons, small pairs, small triples and mixed pairs. On the two laws, the expectations of the corresponding type statistics
$$
1,\quad s,\quad l,\quad \binom s2,\quad \binom s3,\quad sl
$$
are respectively $1,1,\kappa,e_2,e_3,\kappa$. Indeed these are the source expectations by inspection of the source column. The target changes preserve the expectations because
$$
(1,0,0,0,0,0)+(1,4,0,6,4,0)
+4(1,1,2,0,0,2)+6(1,2,0,1,0,0)
=4(1,3,0,3,1,0)+8(1,1,1,0,0,1).
$$
Thus an individual small singleton has marginal $1/m$ and a big singleton has marginal $\kappa/\ell$. Division by the number of masks of each compatible type gives moments $1/m^2$, $1/m^3$ and $\kappa/(m\ell)$ for a small pair, a small triple and a mixed pair, respectively. These are exactly the products of their singleton marginals.

In any coupling, the event $Y=\varnothing$ has probability $t$ greater than the event $X=\varnothing$. Consequently $X\ne\varnothing,\ Y=\varnothing$ has probability at least $t$. Every such $X$ has at least two labels. Finally, $e_3\to1/6$, $\kappa\to1/2$ and the marginals tend to zero as $m,\ell\to\infty$.

## Six-label exact replay

For $m=4$ and $\ell=2$, the marginal probabilities are $1/4$ and $7/32$. In units of $1/128$, the source gives mass 40 to the empty mask, mass 4 to each small pair, mass 2 to each small triple, and mass 7 to each mixed pair. The target gives mass 42 to the empty mask, mass 2 to the set of four small labels, mass 6 to each small pair, mass 2 to each mask with one small and two big labels, and mass 5 to each mixed pair. The deficit is $2/128=1/64$. [OneDeletionMomentObstruction.lean](OneDeletionMomentObstruction.lean) checks feasibility, factorization and the deficit on this six-label instance by kernel evaluation.

For arbitrary compatible moments, a six-label example with no source empty mass gives a deficit of $1/12$. Use aggregate source weights $4,8$ on types $(3,0),(1,1)$ and target weights $1,1,4,6$ on $(0,0),(4,0),(1,2),(2,0)$, with denominator 12. The same moment identity applies. Lean checks this example as well.

## Consequence for a rooted construction

Scale all six predecessor costs by one half and append a new largest label $q$ of cost $1/2$. Give the root and every predecessor price one. On a mask containing $q$ the target increment at that root is
$$
F_q(V)=(V+1-1)_+-(V-1)_+=\min(V,1)\qquad(V\ge0),
$$
where $V$ is the predecessor load. Extend this formula by $F_q(V)=0$ for $V<0$. A rootwise polynomial supported on admissible predecessor monomials that satisfies $P_q\le F_q(V)$ on all predecessor masks and $P_q\ge F_q(V-1)$ on all feasible predecessor masks would therefore satisfy
$$
P_q(D)\le\mathbf 1_{|D|\ge1},\qquad
P_q(D)\ge\mathbf 1_{|D|\ge2}\quad\text{on feasible links}.
$$
After rescaling, the feasible links are exactly the original feasible masks. Taking expectations under the two six-label laws contradicts their equal compatible moments and the gap above. Thus a separate local one-unit deletion bound cannot be imposed on every root.

## Rank two and arithmetic scope

For feasible rank at most two, the analogous event comparison for a monotone Boolean function $f$ holds. Assume $f(\varnothing)=0$, as the other case is trivial. For each mask let $k$ count its labels of cost at most $1/2$ with $f(\{i\})=1$. The polynomial $k-\binom{k}{2}$ uses only feasible singletons and pairs. It is at most $f$ on all masks, since it is zero when $k=0$ and at most one otherwise. On feasible masks it is nonnegative. If a feasible nonempty mask retains $f=1$ after deleting any one of its labels, it must be a pair with both singletons positive. At least one label has cost at most $1/2$, so the polynomial equals one. This gives the event inequality by compatible moments.

The proposition concerns the stronger coupling property. The hinge comparison uses a common target budget without a rowwise assignment. In arithmetic the logarithmic prime costs also constrain reciprocal masses. In particular, the interval of exponents $(1/4,1/3]$ has reciprocal mass $\log(4/3)+o(1)$, whereas the construction puts reciprocal mass one at the small cost. The obstruction therefore applies to a proof of one-deletion matching from compatible moments alone.
