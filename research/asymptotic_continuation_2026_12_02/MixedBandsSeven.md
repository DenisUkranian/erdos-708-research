# A continuous mixed-price class at rank seven

Let each cost $x_i$ be in $(1/8,1]$. With $\varepsilon=1/100000$, permit arbitrary prices independently in
$$
\{0\}\ \,\cup\ \, [1/6-\varepsilon,1/6+\varepsilon]
\ \,\cup\ \, [5/6-\varepsilon,5/6+\varepsilon].
$$
Feasibility means total cost at most one. For every $d\in[0,1]$ there is one feasible-monomial polynomial below $(W-d)_+$ on every mask and above $(W-d-1)_+$ on every feasible mask. In the prime application this allows both external price bands on $p>M^{1/8}$ together with arbitrary prices on a subpower core and zero intervening prices.

## Stability at threshold one

For this step use the larger radius $\eta=1/2000$ around the two positive centers. Delete zero-price labels. Use the root charges and the first-six slack correction from [MixedGridSeven.md](MixedGridSeven.md). The target estimates hold for arbitrary real prices. The two bands use the first and last coefficient rows, so no row changes inside either band. The source baseline is nonnegative at every rank at most seven by the deterministic score bound.

On a source mask with at most six labels, write $\bar w_i$ for the corner price $1/6$ or $5/6$ and $\Delta=\max_i|w_i-\bar w_i|\le\eta$. If $W(\bar w)<2$, then $W(\bar w)\le2-1/6$ and $W(w)<2$, so nonnegativity suffices. Otherwise the exact margin table in [MixedGridSeven.lean](MixedGridSeven.lean), with the source shapes from [ThirdFloorSeventh.md](ThirdFloorSeventh.md), gives
$$
P(\bar w) -(W(\bar w)-2)\ge1/12
$$
except for the rank-four shape with the penultimate label omitted at the last root and prices $(1/6,1/6,5/6,5/6)$ in cost order.

Here is a uniform error bound away from that exception. The root functions $e_i$ and $v_{ij}$ change by at most $4\Delta$ and $11\Delta$, respectively, by their explicit min and positive-part definitions. The map $(u,v,s)\mapsto uv/s$ on $0\le u,v\le s$ is extended by zero when $s=0$. It changes by at most $|\Delta u|+|\Delta v|+|\Delta s|$ along segments in that convex domain, since all three partial derivatives have absolute value at most one for $s>0$. Thus the change of one term $e_i e_j/t$ is at most $9\Delta$, and of $v_{ij}e_k/t$ at most $16\Delta$. There are at most $\binom n2$ eligible edges and $(n-2)_+\binom n2$ edge/outside-vertex combinations at a root with $n$ roster predecessors. Both bands have $h=0$. The change of a root charge is at most $L(n)\Delta$, where
$$
L(n)=4n\alpha+9\binom n2\beta+
11\binom n2|c-f(n-2)|+
16(n-2)_+\binom n2g.
$$
Lean checks the bounds $(0,2,7,17,33,56)$ for $n=0,1,2,3,4,5$ for the two rows. These bounds are increasing, so summing over the at most six root positions costs at most $115\Delta$. The source hinge changes by at most $6\Delta$. The total $121\eta$ is less than $1/12$, proving the baseline in the strict-margin cases.

In the exceptional shape, the two high-price roots both see the two low predecessors and no other predecessor. Write the low prices $a,b$ and the high prices $t_1,t_2$. Put $A_j=(a+t_j-1)_+$ and $B_j=(b+t_j-1)_+$. No $e_i$ is clipped, since the low prices plus half a high price are less than one. The last coefficient row gives the charge
$$
A_j+B_j-\frac{2}{3t_j}A_jB_j\ge\frac56(A_j+B_j).
$$
Indeed $A_j,B_j\le t_j/2$ implies $A_jB_j\le(t_j/4)(A_j+B_j)$. Summing $(A_j+B_j)$ over the two roots gives at least $2(W-2)$. Therefore these roots suffice whenever the source excess is positive. This proves the source baseline through rank six. The original first-six slack recovery pays rank seven as in the grid proof.

## Every threshold for the narrower bands

The sixth-grid proof has the stronger lower bound $(W-2d)_+$ for every $d\in[0,1]$. At a grid endpoint its lower bound is $R+d(V-2)_+$, where $W=R+dV$ and $R\ge0$, so it is at least $(W-2d)_+$. The same convex interpolation in $d$ between endpoints preserves this stronger bound.

Now return to the stated radius $\varepsilon$. Choose $\bar w_i$ as the corresponding exact center for positive prices and zero at zero prices. Put $b=1-6\varepsilon$. At each label, $b\bar w_i\le w_i$ and $w_i-b\bar w_i\le6\varepsilon$. On a feasible mask the total loss in load is at most $42\varepsilon$.

If $d\le1-42\varepsilon$, use $b$ times the grid polynomial for $\bar w$ at threshold $d/b$. It is at most $(b\bar W-d)_+\le(W-d)_+$. On a feasible mask it is at least $(b\bar W-2d)_+\ge(W-d-1)_+$, since $W-b\bar W\le42\varepsilon\le1-d$.

If $d>1-42\varepsilon$, normalize the actual prices by division by $d$. The normalized prices satisfy
$$
\left|w_i/d-\bar w_i\right|\le \frac{36\varepsilon}{1-42\varepsilon}<\eta.
$$
The numerator bound uses $\bar w_i\le5/6$. In particular the normalized prices stay below one. The threshold-one result for the wider bands applies. Multiplying by $d$ gives the target bound and the stronger source lower bound $(W-2d)_+$. These two cases prove the statement for all thresholds.

For the prime application, normalize external costs by $x_p=\log(p)/\log(M)$ and use the [compatible moment transfer](MomentRoute.md). The finite margin and rational Lipschitz constants are checked in Lean. The passage to continuous prices and all thresholds uses the written estimates above.
