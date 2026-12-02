# Feasible rank six with prices at or above one half

For arbitrary additive costs in $(0,1]$, assume the maximum feasible rank is six and every nonzero price is in $[1/2,1]$. There is a single feasible-monomial certificate for the two hinges for every $d\in[0,1]$. The threshold convention and the guarded first-five extension are as in [FiveRank.md](FiveRank.md).

Discard zero-price labels. Normalize a positive threshold $d$ to one by writing each price as $d\min(w_i/d,1)+(w_i-d)_+$. The normalized nonzero prices still lie in $[1/2,1]$. The case $d=0$ is linear. It suffices to handle corner prices $1/2$ and $1$. Indeed independent rounding to these two values preserving each mean leaves the expected target hinge unchanged on every mask: on masks with at least two active labels the target hinge is linear, and on smaller masks it vanishes. The source hinge is convex, so averaging the corner certificates gives a certificate for the original prices.

## Corner baseline

For each root $q$ in ascending cost order put $C_j=\{p<q:jx_p+x_q\le1\}$ for $j=2,3$. At a root of price one use the pair polynomial $P_q$ of [FiveRank.md](FiveRank.md) on $C_2$.

For a root of price $t=1/2$ let $S=B\cap C_3$, $n=|S|$ and $F(v)=\min(t,(v+t-1)_+)$. Write $c_i=F(w_i)$ and $c_{ij}=F(w_i+w_j)-(c_i+c_j)/2$. These quantities are nonnegative by monotonicity. Define
$$
Q_q(B)=\frac{7-n}{12}\sum_{i\in S}c_i
       +\frac{5-n}{6}\sum_{\{i,j\}\subseteq S}c_{ij}.
$$
The two coefficients are respectively lower bounds for $1/n$ and $1/\binom n2$ in the relevant integer ranges $n\ge1$ and $n\ge2$. They are secants through the adjacent integers 3 and 4 for the two convex reciprocal functions. Replacing them by the reciprocals gives the mean of $F$ on the first $\min(2,n)$ labels of a random permutation, by telescoping the first two expected increments. Therefore $Q_q(B)\le F(W(S))$. The root and any three labels in $C_3$ are compatible, so every monomial is feasible. Both coefficients used are nonnegative through $n=5$.

Let $h$ count the price-one labels in $B\cap C_2$. At a low root use
$$
P_q(B)=\frac23 Q_q(B)+\frac16\frac{h(5-h)}6.
$$
The second summand is one third of a lower estimate for the target increment $t$ if $h>0$, and zero if $h=0$. Thus this is a convex combination of two rootwise minorants. Its support is feasible and it is nonnegative on masks with at most five predecessors. Root payments are taken to be zero when their root is absent.

The baseline $P=\sum_q P_q$ is below the target hinge and has nondecreasing slack along prefixes. On feasible ranks zero through two it is nonnegative. For ranks three to five the following bounded enumeration verifies $P(B)\ge(W(B)-2)_+$.

In a feasible mask, $n_2=|B_{<q}\cap C_2|$ includes all previous labels except possibly the penultimate at the last root. The cheap set $C_3$ is a prefix of $C_2$, and $0\le n_2-n_3\le2$ because each label in their difference costs more than $(1-x_q)/3$. At rank three allow any $0\le n_3\le n_2$. At rank four every nonfirst root sees at least the first label in $C_3$: the other three labels cost at least three times its cost. At rank five the second root sees the first, and every later root sees the first two in $C_3$. For a later root there are three other labels of cost at least the second cost, among the four outside the root. These are sufficient count constraints, so the finite check may cover extra patterns as well. Enumerate both last-root omissions, all allowed $n_3$ counts, and every assignment of half and unit prices. [HalfFloorSix.lean](HalfFloorSix.lean) verifies every inequality in this enumeration over the rationals.

## Recover the first-five slack

Add the guarded first-five selector with coefficient $(W(D)-1)_+-P(D)$ on each candidate five-prefix $D$. On arbitrary targets at most one true prefix contributes and all false terms are nonpositive. The nondecreasing slack bounds the additional payment. On feasible masks of rank at most six, any false five-prefix skips at most one present label before its last label and its lower emptiness evaluation is therefore zero. On a feasible rank-six mask the sixth label guarantees the guard of the true first five. Their target hinge is then paid in full, and the last root is nonnegative. Dropping the last price costs at most one, so this pays the source hinge. This completes the corner proof and the averaging gives the claimed interval of prices.
