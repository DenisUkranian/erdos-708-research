# A certificate for arbitrary feasible geometry of rank at most four

Let the finite label set have costs $x_i\in(0,1]$ and prices $w_i\in[0,1]$. Feasibility means total cost at most one. Assume every feasible mask contains at most four labels. There is one polynomial supported on feasible subsets that minorizes $(W-d)_+$ on every mask and majorizes $(W-d-1)_+$ on every feasible mask, for every $0\le d\le1$. No reciprocal moment or independence assumption is needed, and subsets of the same rank may differ in feasibility.

It suffices to take $d=1$. For $d=0$ the linear weight suffices. For $d>0$ put $v_i=\min(w_i/d,1)$ and $R(B)=\sum_{i\in B}(w_i-d)_+$. Then $(W-d)_+=R+d(\sum_B v_i-1)_+$. If $R>0$ some $v_i=1$, which gives the equality; if $R=0$ it is immediate. Also $(W-d-1)_+\le R+d(\sum_B v_i-2)_+$ since $R\ge0$ and $d\le1$. Thus the certificate for the normalized prices, multiplied by $d$ and plus $R$, supplies the desired polynomial.

## One polynomial on all target masks

Order labels by increasing cost, with a fixed order for ties. For $q$ with positive price set $C_q=\{p<q:2x_p+x_q\le1\}$ and $u_{pq}=(w_p+w_q-1)_+/w_q$. For each $p\in C_q$, $u_{pq}\in[0,1]$. Define

$$
G(B)=\sum_{q\in B,\,w_q>0} w_q
\left(\sum_{p\in B\cap C_q}u_{pq}
-\sum_{\{p,r\}\subset B\cap C_q}u_{pq}u_{rq}\right).
$$

Each monomial is feasible because $q$ with any two members of $C_q$ has cost at most one. Terms with zero-price roots are zero. If $V_q$ is the sum of all prices of predecessors of $q$ in $B$, then

$$
w_q\sum_{p\in B\cap C_q}u_{pq}\le(V_q+w_q-1)_+.
$$

When $k\ge1$ summands are positive, their sum is the sum of those $k$ predecessor prices plus $k(w_q-1)\le w_q-1$. When none is positive the inequality is immediate. The quadratic expression in parentheses is at most $\min(1,\sum u_{pq})$ for any number of predecessors. For example, it lower-bounds the probability of at least one success among independent Bernoulli trials with those parameters by the first two Bonferroni terms, and that probability is at most the stated minimum. Consequently the root term is at most $\min(w_q,(V_q+w_q-1)_+)$, precisely the increment in the target hinge when $q$ is added. Sum the increments to get $G\le(W-1)_+$ on every mask.

## Source bound

For a feasible mask, every root except the last sees all its preceding labels: a later label has cost at least that of each of them. The last root can exclude at most its immediately preceding label, since two earlier costs greater than $(1-x_q)/2$ would violate the total budget. For at most three eligible predecessors the quadratic expression is nonnegative, since $u_pu_r\le(u_p+u_r)/2$ and each $u_p$ occurs in at most two pairs. This pays the required source bound for at most two labels.

For three labels with prices $a,b,c$ in cost order, the second root sees the first and the third sees at least the first. The optional second predecessor at the third root does not decrease its two-term expression. Hence $G\ge(a+b-1)_++(a+c-1)_+\ge (a+b+c-2)_+$, using $a,b,c\le1$ and nonnegativity.

For four labels write their prices as $a,b,c,e$ in cost order, and let $\Delta=\min(1-a,1-b)$. Each of the roots $c,e$ sees both $a,b$. If its price is $t>0$, the quadratic expression from these two predecessors, multiplied by $t$, is

$$
t-\frac{\min(t,1-a)\min(t,1-b)}t\ge t-\Delta .
$$

The same bound holds when $t=0$. At the last root an additional predecessor may decrease this expression, but the decrease is at most $t(u_{a,t}+u_{b,t}-1)_+$. If either parameter is zero the decrease is zero. Otherwise this bound equals $(a+b+t-2)_+\le(a+b-1)_+$. The second root contributes exactly $(a+b-1)_+$ and pays this potential decrease. Therefore $G\ge c+e-2\Delta\ge a+b+c+e-2$, since $2\Delta\le2-a-b$. The nonnegativity already shown also gives $G\ge(W-2)_+$.

This is an exact finite certificate with arbitrary actual costs up to feasible rank four. On one consecutive-integer interval the still open mixed-price issue involves higher feasible ranks. In particular, the displayed polynomial alone fails on five feasible labels all of price $1/2$: each individual paired excess is zero while the source hinge is $1/2$. This failure concerns this polynomial, not the rank-five finite certificate conjecture. The Lean file verifies the main local inequalities and the five-label numerical obstruction.
