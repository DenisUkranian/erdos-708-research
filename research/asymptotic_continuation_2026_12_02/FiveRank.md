# A common hinge certificate through feasible rank five

Let the finite label universe have costs $x_i\in(0,1]$ and prices $0\le w_i\le1$. A mask is feasible when $x(B)=\sum_{i\in B}x_i\le1$. Write $W(B)=\sum_{i\in B}w_i$. For every $d\in[0,1]$, if every feasible mask contains at most five labels, there is one multilinear polynomial $G$ supported on feasible nonempty monomials such that
$$
G(B)\le (W(B)-d)_+\quad\text{for every }B,qquad
G(B)\ge (W(B)-d-1)_+\quad\text{for every feasible }B .
$$
The certificate allows both parities for the same last label, with arbitrary additive costs and prices.

It suffices to prove $d=1$. For $d=0$ use the linear load. For $0<d<1$, write $w_i=d v_i+r_i$ with $v_i=\min(w_i/d,1)$ and $r_i=(w_i-d)_+$. Put $V=\sum_B v_i$ and $R=\sum_B r_i$. The upper hinge is exactly $R+d(V-1)_+$ because whenever $R>0$ at least one $v_i=1$. The source hinge is at most $R+d(V-2)_+$ because $1\ge d$. Thus add the linear remainder $R$ to the certificate for normalized prices multiplied by $d$.

## 1. Rootwise baseline

Order the universe by increasing cost with a fixed tie-break. For a root $q$ of positive price $t=w_q$, let its eligible predecessors be $C_q=\{i<q:2x_i+x_q\le1\}$. Put $u_i=(w_i+t-1)_+/t$ for $i\in C_q$. At a mask containing $q$, use the root term
$$
P_q(B)=\frac{t}{3}\left(2\sum_{i\in B\cap C_q}u_i-\sum_{\{i,j\}\subseteq B\cap C_q}u_i u_j\right).
$$
At a mask not containing $q$, or at a zero-price root, take this term to be zero. All its monomials are feasible, since $x_i+x_j+x_q\le1$ for $i,j\in C_q$. Let $P=\sum_q P_q$.

For an arbitrary target mask $B$, let $A_q$ be the load of all its predecessors of $q$. Each $u_i\in[0,1]$, and $t\sum u_i\le(A_q+t-1)_+$. To see this, sum the preceding prices for which $w_i+t-1>0$, add $t-1$ once per such price, and use $t\le1$. If there are none the bound is immediate. With independent Bernoulli variables of means $u_i$ and sum $K$, $P_q/t$ is the expectation of $K(5-K)/6$. For every nonnegative integer $k$, $k(5-k)/6\le\mathbf1_{k>0}$. Consequently
$$
P_q(B)\le \min\{t,(A_q+t-1)_+\}
=(A_q+t-1)_+-(A_q-1)_+ .
$$
In particular the target slack $s(B)=(W(B)-1)_+-P(B)$ is nonnegative and can only increase as later labels are appended to a prefix.

On any feasible mask of at most six labels, there are at most five predecessors and $k(5-k)/6\ge0$ for $0\le k\le5$. Every root term is therefore nonnegative there. Every root except the last sees all its predecessors because a later label of cost at least that of each predecessor gives the required budget. At the last root at most one predecessor can be ineligible, and if there is one it is the penultimate label.

On a feasible mask of rank three with prices $a,b,c$ in cost order, roots $b,c$ both see $a$. A second eligible predecessor cannot decrease a root's value. As each of $(a+b-1)_+$ and $(a+c-1)_+$ is at least $(a+b+c-2)_+$, the sum of these two single-predecessor terms, each with factor $2/3$, suffices. At rank four, with prices $a,b,c,e$, roots $c,e$ both see $a,b$. With just those predecessors the expression for root price $t$ is
$$
\frac{t}{3}(2u_a+2u_b-u_a u_b)\ge \frac{t}{2}(u_a+u_b)
\ge t-\frac{(1-a)+(1-b)}2 .
$$
The first inequality is $2u_a u_b\le u_a+u_b$. An optional third predecessor does not decrease the expression, since its increment equals $tu_3(2-u_a-u_b)/3$. Adding over $t=c,e$ proves $P(B)\ge W(B)-2$. Nonnegativity handles a nonpositive right side and all masks of rank at most two. Thus $P$ already certifies all feasible ranks through four.

## 2. Recover the slack of the first four labels

For each four-label set $D$ write $r=\max D$ in the fixed order, $E_D=\{i<r:i\notin D\}$, and $R_D=1-x(D)$. Include only $D$ for which $R_D\ge x_r$. With the bounded-budget lower emptiness polynomial $H_R$ from [the parity certificate](ParityHinge.md), define
$$
G(B)=P(B)+\sum_{\substack{|D|=4\\R_D\ge x_r}}
 s(D)y_D(B)H_{R_D}(B\cap E_D).
$$
Every forbidden label costs at most $x_r\le R_D$, so the emptiness polynomial applies. Its support uses at most the residual budget. This proves feasibility of the combined monomials.

On a target, all false-prefix terms are nonpositive. There is at most one true-prefix term, for the actual first four labels $D$. When present it pays $s(D)\le s(B)$ by the rootwise slack estimate. Thus the polynomial still lies below the **single** target hinge.

On a feasible mask of rank at most five, any false first-four candidate misses at most one label before its last label. The ordered emptiness polynomial is exactly zero at any feasible singleton. Hence there are no negative false-prefix payments on such source masks. Ranks at most four retain their baseline bound. On a feasible rank-five mask the actual first four labels pass the guard because the fifth costs at least $x_r$. Their slack is fully recovered. The last baseline root is nonnegative, so the resulting value is at least $(W(D)-1)_+$. The fifth price is at most one, giving $(W(D)-1)_+\ge(W(B)-2)_+$.

## Arithmetic consequence

For arbitrary prices on external primes $p>M^{1/6}$ and arbitrary prices on primes $p\le M^{o(1)}$, with intermediate prices zero, the coefficient-two hinge comparison follows with $o(M)$ error, uniformly in the interval shift. Indeed the external costs $x_p=\log p/\log M$ have no feasible mask of six labels. Apply the finite certificate after capping each valuation, separating the small-prime profile, and using the compatible moment transfer in [MomentRoute.md](MomentRoute.md). The reciprocal mass of the external primes is bounded by Mertens' theorem. With small primes kept as the subpower core in that transfer, no lower price cutoff is needed in this restricted class. The resulting LP comparison gives $2+o(1)$ at fixed positive density when restricted to this support of prices. This proves a sufficient new class of dual vectors. In particular, a fixed-gap sequence with $n/M\ge\rho>0$ and $\tau(A,I)\ge(2+\delta)n$ must have, for each subpower core cutoff $y$,
$$
\sum_{y<p\le M^{1/6}}\frac{w_p}{p-1}\ge\delta\rho-o(1)
$$
in an optimal dual vector. Indeed deleting the intermediate prices can decrease the dual objective by at most $M$ times the displayed reciprocal mass, because the target penalty also decreases. The unrestricted comparison still allows arbitrarily small fixed positive external exponents.

The Lean file checks the scalar inequalities. A separate Python replay verifies the assembled polynomial on exact rational sample geometries. The source proof above holds for all real costs and prices.
