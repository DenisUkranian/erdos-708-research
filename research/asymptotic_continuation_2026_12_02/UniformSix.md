# Mixed-rank budgets through rank six at a common price

Suppose every feasible mask for additive label costs $x_i\in(0,1]$ has
at most six labels. Then the desired two-hinge polynomial exists for
arbitrary costs if all nonzero labels have a common price
$\theta\in[0,1]$. The case $59/100\le\theta\le1$ follows from
AboveHalfSix. Here is a separate degree-four certificate for
$0\le\theta\le59/100$, allowing both boundary parities at one last label.

It suffices to treat demand threshold $d=1$ by the clipping argument
of FiveRank. The clipping preserves equality of the positive normalized
prices, including when the normalized price is one. Delete zero-price
labels. For $\theta\le1/3$ the source hinge vanishes, so take the zero
polynomial.

## Rootwise payment

Order labels by ascending cost. At a present root $q$, use only preceding
labels with $3x_i+x_q\le1$, and let $N$ be their number. Put
$$
 g_1(N)=\frac{N(5-N)}6,\qquad
 g_2(N)=\frac12\left(\binom N2-\binom N3\right).
$$
For every nonnegative integer $N$, these are at most
$1_{N\ge1}$ and $1_{N\ge2}$, respectively. For $N=0,\ldots,4$
this is immediate. For $N\ge5$ both polynomials are nonpositive,
using $g_2(N)=N(N-1)(5-N)/12$. Both are nonnegative when $N\le5$.

If $1/3<\theta\le1/2$, give the root charge
$(3\theta-1)g_2(N)$.
Indeed the clipped marginal of the target hinge vanishes at zero or
one predecessor, is $3\theta-1$ at two, and is nondecreasing thereafter.
If $1/2\le\theta\le59/100$, put $s=2\theta-1$, and charge
$$
 s g_1(N)+(\theta-s) g_2(N).
$$
The actual marginal using these predecessors is precisely
$s1_{N\ge1}+(\theta-s)1_{N\ge2}$. Both formulas therefore underpay
the actual marginal using all predecessors, even on target masks
oversized in cost. The charges telescope below that single target
hinge. Every expanded monomial fits the budget because the root and
any three labels in its candidate set have combined cost at most one.

## Feasible source rows

For rank $m$, at root $j$ in index order there are $j-1$
predecessors and $m-j$ later labels. For $j\le m-2$ the whole
predecessor set is eligible, since two later labels supply the budget
for testing $3x_i+x_q$. At the penultimate root at most one
predecessor is ineligible, and at the last root at most two are
ineligible. Otherwise there would be at least three non-root labels
of cost strictly above $(1-x_q)/3$, contradicting feasibility.

Therefore the eligible counts at ranks four, five, six belong to
the respective lists
$$
(0,1,\{1,2\},\{1,2,3\}),\quad
(0,1,2,\{2,3\},\{2,3,4\}),\quad
(0,1,2,3,\{3,4\},\{3,4,5\}).
$$
All root charges are nonnegative in these lists and on lower ranks.
For $\theta\le1/2$ the source hinges through rank four vanish.
The displayed $g_2$ gives total payment at least
$\tfrac32(3\theta-1)$ for rank five and
$\tfrac52(3\theta-1)$ for rank six. These are at least
$5\theta-2$ and $6\theta-2$, respectively.

For $1/2\le\theta\le59/100$, ranks through three have zero source
hinge. The root values at eligible counts $1,2,3,4,5$ are respectively
$2s/3,(\theta+s)/2,\theta,\theta-s/3,0$.
The minimum among counts $1,2,3$ is $2s/3$, so rank four pays at least
$2s=4\theta-2$. The minimum among counts $2,3,4$ is
$(\theta+s)/2$, since $s\le9/50$ and $5s\le3\theta$.
Thus rank five pays at least $3\theta/2+13s/6$, and rank six pays at
least $(25\theta-5)/6$. These exceed or equal the respective source
hinges, by the scalar checks in UniformSix.lean.

## A nonconstant low-price band at threshold one

Use any $1/3\le b\le1/2$ and $a\in[(12b+1)/15,b]$. If
all nonzero actual prices belong to $[a,b]$, the preceding low-price
certificate with common parameter $a$ remains below the target
hinge at $d=1$. This follows because each target marginal increases
with both its root price and its predecessor load. The source
at rank at most four has zero excess, and the same charges pay
at least $3(3a-1)/2$ and $5(3a-1)/2$ at ranks five and six.
Our cutoff on $a$ implies these are at least $5b-2$ and $6b-2$.
In particular $[7/15,1/2]$ is admissible. The unequal-price claim
uses threshold $d=1$. Both claims use one common polynomial on
the two parities. Arbitrary unequal prices at rank six remain open
in this argument.

## Rank seven for common prices at most one half and threshold one

At $d=1$ and common price $\theta\in(1/3,1/2]$, replace $g_2$ by
$$
 h_2(N)=\tfrac13\binom N2-\tfrac14\binom N3
       = \frac{N(N-1)(6-N)}{24}.
$$
It is again a target lower bound for $1_{N\ge2}$. Its values at
$N=2,3,4,5,6$ are $1/3,3/4,1,5/6,0$, and it is nonpositive for
$N\ge7$. It is nonnegative on every feasible source root through rank
seven. Give each root payment $(3\theta-1)h_2(N)$ and let $P$ denote the
total. The feasible eligible-count patterns above show that ranks
five and six pay at least $3\theta-1$ and
$31(3\theta-1)/12$, respectively. These dominate $5\theta-2$ and
$6\theta-2$. The source hinge at lower ranks vanishes.

To handle rank seven, recover the slack
$((W(D)-1)_+-P(D))$ of a true first-six prefix $D$ with the guarded
lower-emptiness polynomial, using the same correction as in FiveRank.
This correction stays below the available target slack because $P$
is a sum of rootwise minorants. On a feasible rank-seven source
mask, at most one label can be skipped by a false first-six prefix,
so there are no negative false-prefix terms. The true prefix passes
its guard using the last label. The modified polynomial pays the
target hinge of the first six labels, and that covers the source
hinge after the last label of price at most one.
