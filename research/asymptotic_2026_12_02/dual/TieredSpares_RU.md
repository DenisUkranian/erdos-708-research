# Two reserved prime factors with a row-dependent price bound

Let $J=[1,M]\cap\mathbb Z$, let $I$ be an arbitrary interval of $M$ positive integers, and set $X(v)=\sum_{p\le M}w_p v_p(v)$ for prices $0\le w_p\le1$. Choose any $y=y(M)\ge1$ such that $\log(2y)=o(\log M)$. On each $v\in J$ consider the distinct primes $p>y$ dividing $v$ with positive price. If the set is nonempty, temporarily remove its highest-priced prime, breaking ties by removing the largest prime. Let $C(v)$ be the sum of the prices of the two numerically largest remaining primes, taking only those available if fewer than two remain. Uniformly in the shift and the prices, for $0\le t\le1$,
$$
 \mathbb E_I\min(t+X,1)\le\mathbb E_J\min(t+X,1+C(v))+o(1). \tag{1}
$$
Here each expectation denotes the uniform average on the indicated interval. In particular, for $t=0$ and any $A\subseteq J$ of size $n$,
$$
 \sum_A X-\sum_I(X-1)_+\le n+\sum_{v\in A} C(v)+o(M). \tag{2}
$$
The sum of the second- and third-highest exterior prices on the row, padded with zeros, also bounds $C(v)$ and can replace it on the right of (2). Exterior prices at most $1/2$ recover the earlier comparison with cap two. Formula (1) permits light and heavy prices on the same row. At $n\ge\rho_0M$ for fixed $\rho_0>0$, a witness exceeding $(2+\varepsilon)n$ requires the average of $C(v)$ on $A$ to be at least $1+\varepsilon-o(1)$.

## Discrete calculation

Fix an integer $j\ge3$, let $Y=M^{1/j}$, and first consider the distinct active primes above $Y$. Repeated exterior occurrences change the average of either bounded cap by $o_j(1)$. On either interval the fraction of rows divisible by the square of some $p>Y$ is at most $\sum_{p>Y}p^{-2}+O(\pi(M)/M)$. Let $C_Y$ denote the corresponding cost at cutoff $Y$. We have $C_y\ge C_Y$ if $y\le Y$. All newly admitted primes are smaller than every old prime. If the deleted highest-price prime stays the same, a new prime can only fill an empty slot. If a new prime is deleted instead, the former price maximum returns. If it displaces one of the two previous numerically largest primes, its price is at least the displaced price. Thus it suffices to establish (1) with $C_Y$, and then take the successive limits in $M$ and $j$.

Write $s=t+\sum_{p\le Y}w_p v_p(v)$, $h=1-s$ on $s<1$, and let $W$ be the sum of the prices of the distinct active exterior divisors. On $s\ge1$ the target cap equals one, and the canonical cap is at least one. On $s<1$ we have
$$
 \min(s+W,1)=s+W-(W-h)_+,\qquad
 \min(s+W,1+C_Y)=s+W-(W-h-C_Y)_+ .
$$
It suffices to compare the hinges on these unsaturated rows and transfer the common linear terms. The latter transfer is given below.

Order the exterior primes by increasing price, with ties settled by increasing numerical value. Before adding a prime $q$ present on a given row, let $D_q$ be the total price of its present predecessors, omitting the two numerically largest. Take $D_q=0$ if there are fewer than two predecessors. The change in this total after adding $q$ is zero, the price of $q$, or the price of the displaced reserved prime. In each case $0\le\Delta D\le w_q$. Define
$$
 m_{h,w}(a)=(a+w-h)_+-(a-h)_+=\int_0^w1_{a>h-z}\,dz .
$$
Then $m_{h,w_q}(D_q)\ge(D_q+\Delta D-h)_+-(D_q-h)_+$. Sum up to the last present prime $q_*$, retaining the full increment for $w_{q_*}$ in the last step. This yields
$$
 \sum_{q\mid v}m_{h,w_q}(D_q)\ge (D_{q_*}+w_{q_*}-h)_+
 =(W-C_Y(v)-h)_+. \tag{3}
$$
Both sides vanish on an empty row. Only the resulting upper cap depends on the complete row. The sieve threshold for a given increment can be chosen before applying (3).

## Comparing the increments

The price order prescribes the sequence of exterior indices $q$. Within the predecessor set of each fixed $q$, locate the first threshold crossing in order of **increasing prime size**, as in the [two-spare comparison](../../uniform_three_2026_11_26/TWO_SPARES.md). Fix $q,z$ and consider the rows with $u=h-z\ge0$. A canonical row with $q\mid v$ and $D_q>u$ has a shortest initial segment $B$ of its present active predecessors whose total price exceeds $u$. Write $r=\max B$. At least two distinct numerically larger predecessors remain after $r$. Set $d=q\prod_{p\in B}p$, and let $w$ be the full $r$-smooth part of $v/d$. Then $v=dwm$, with $m$ composite and free of primes $\le r$. Thus $H=M/(dw)\ge r^2$. At fixed $B,w$ the small profile fixes $s$, because all factors of $d$ exceed $Y$ and $m$ has no factor at most $Y$. The factor $w$ contains none of the predecessors of $q$ in $(Y,r]$ omitted from $B$. If $q\le r$, the occurrence of $q$ in $d$ causes no difficulty since $q$ is not its own predecessor.

Each target $b=dwm'$ with $P^-(m')>r$ has the same first crossing $B$ and the same $h$. For fixed $q,z$ these target classes are disjoint. From $b$ one recovers $B$, then $d$, then the full $r$-smooth part of $b/d$. This requires only that the predecessor set of $q$ be fixed before looking at the row. For $v_0=\log H/\log r\in[2,j]$, the rough-composite comparison gives
$$
 \#\{m\le H:P^-(m)>r,\ \Omega(m)\ge2\}
 \le\#\{m':dwm'\in I,\ P^-(m')>r\}+o_j(H/\log r).
$$
The error is uniform in $d,w,r,I$. This follows from Buchstab's estimate on the canonical interval and the lower linear sieve on the shifted interval, using $e^{-\gamma}f(v_0)\ge\omega(v_0)-1/v_0$ as proved in the two-spare comparison. To sum the errors use $\sum_w1/w\le1+\log M$, $\log r\ge(\log M)/j$, and the bound $\sum_d1/d\le\prod_{Y<p\le M}(1+1/p)=O_j(1)$ on distinct squarefree $d$. Though the distinguished $q$ may not be the largest numerical prime, there are at most $j$ choices of $q$ for a given $d$. At fixed $j$ the aggregate error is $o_j(M)$. Each integral in $z$ has length at most one.

For $u\ge0$, the resulting target contributions to the ordinary increments $m_{h,w_q}$ of the **whole** preceding load dominate the canonical increments in (3) up to the stated error. The ordinary increments telescope to $(W-h)_+$. For $u<0$ the target indicator is one and the canonical indicator at most one. Transfer of a single prime with a fixed core condition handles this case.

## The small core and the limits

On every interval of length at least $M^{1/\sqrt j}/2$, the total variation distance between the valuation profile through $Y$ and independent geometric valuations is $O(e^{-c\sqrt j\log j})+o_j(1)$ for sufficiently large fixed $j$, by the [small-profile comparison](../../unrestricted_shifts_2026_11_26/SUBPOWER_PROFILES.md). On multiples of $q>Y$ one can divide the interval by $q$ without changing the small-prime profile. For $q\le M^{1-1/\sqrt j}$ the errors on bounded core functions sum to $O((1+\log j)e^{-c\sqrt j\log j})+o_j(1)$ after division by $M$. Endpoint errors contribute $O(\pi(M)/M)=o(1)$. Larger $q$ have total reciprocal mass $O(j^{-1/2})+o_j(1)$. This transfers $\min(s,1)$, $W1_{s<1}$ and the contribution from $u<0$, since the coefficient for each exterior prime is bounded by one. First send $M\to\infty$ at fixed $j$, then $j\to\infty$. This proves (1). To obtain (2), use $\sum_I X\ge\sum_J X$ by counting multiples of prime powers, and $\min(X,1+C)\le X$ on $J\setminus A$.

[The Lean checks](TieredSpares.lean), using Lean 4.30.0 and its standard library, verify conservation and monotonicity in the update of the two reserved primes, the increment bounds, and telescoping up to a last pivot at full price for any finite list of rational prices. The sieve and small-profile estimates enter in the written argument.

## Saturation by light prices on a row

At fixed $j$ the proof gives a smaller canonical cost. Set $G_j(v)=1$ on $s\ge1$ and on $s<1$ put
$$
 G_j(v)=s+\sum_{q\in B(v)}\min\bigl(w_q,(1-s-D_q)_+\bigr),
 \qquad B(v)=\{q>Y:q\mid v,\ w_q>0\}.
$$
Subtract all the increments on the left of (3) from $s+W$ and use $w-m_{h,w}(D)=\min(w,(h-D)_+)$. We obtain $\mathbb E_I\min(t+X,1)\le\mathbb E_J G_j+\eta_j+o_j(1)$ with $\eta_j\to0$. Equation (3) and monotonicity under a change of cutoff give $G_j\le\min(t+X,1+C_y(v))$. Rows containing an exterior prime square have density $o_j(1)$, and the compared quantities are at most three, so treating exterior divisibility there by indicators has no effect on the limiting bound.

For $0\le c\le1/2$ let $L_c(v)=\sum_{p:w_p\le c}w_p v_p(v)$. On rows without an exterior prime square, $t+L_c(v)\ge1+2c$ implies $G_j(v)\le1+2c$. If $s<1$, the exterior light prices are processed first. After their last occurrence the price outside the two reserved entries is at least the exterior light load minus $2c$, hence at least $1-s$. As $D$ cannot subsequently decrease, later entries have zero remaining cost. Applying (3) to just the light prefix bounds its remaining cost, including the core, by $1+2c$. For $s\ge1$ the claim follows directly. Thus for $t=0$,
$$
 \sum_A X-\sum_I(X-1)_+
 \le\sum_{v\in A}\bigl[1+C_y(v)-1_{L_c(v)\ge1+2c}\,(C_y(v)-2c)_+\bigr]+o(M).
$$
This requires no restriction on $A$, the relative placement of the two price classes or their total reciprocal mass. In particular, take $c=1/2$, $0<\varepsilon<1$ and fixed positive density. Exceeding $(2+\varepsilon)n$ requires a fraction at least $(\varepsilon/2)/(1-\varepsilon/2)-o(1)$ of $a\in A$ to satisfy both $C_y(a)>1+\varepsilon/2$ and $L_{1/2}(a)<2$. This follows from $C_y\le2$. The Lean file also checks the exact remaining cost of one update and equality between its price and its hinge increment at saturation.
