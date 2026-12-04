# Two hinge functions on additive cost sets of rank at most three

Let $V$ be a finite set of labels with costs $0<c_i\le1$ and prices $0\le w_i\le1$. A mask $D$ is feasible when its cost satisfies $c(D)=\sum_{i\in D}c_i\le1$. Suppose every feasible mask contains at most three labels. For each $d\in[0,1]$ there is a polynomial $G$ supported on feasible monomials, with universally bounded coefficients, satisfying
$$
(W(B)-1-d)_+\le G(B)\quad\text{on feasible masks},\qquad
G(B)\le(W(B)-d)_+\quad\text{on all masks},
$$
where $W(B)=\sum_{i\in B}w_i$. Thus the hinge comparison holds for any two positive measures $\mu,\nu$ with equal feasible inclusion moments when $\mu$ is supported on feasible masks. No independence hypothesis is needed.

## Reduction to prices at most $d$

Write $g_i=(w_i-d)_+$, $u_i=\min(w_i,d)$ and $U(B)=\sum_{i\in B}u_i$. For every mask,
$$
 (W-d)_+=\sum_{i\in B}g_i+(U-d)_+,qquad
 (W-1-d)_+\le\sum_{i\in B}g_i+(U-1-d)_+.
$$
For the equality, any positive $g_i$ implies $U\ge d$. The second inequality follows by monotonicity and the Lipschitz bound for the hinge. The singleton polynomial $\sum_i g_i y_i$ transfers exactly. It suffices to work with $u_i\le d$. At rank at most two the source hinge is zero, since $2d\le1+d$.

## Edges and triples

Order the labels by increasing $c_i$ and write $i<j$ in this order. Include in the graph $E$ the edge $(i,j)$ if $c_i+2c_j\le1$ and $e_{ij}:=(u_i+u_j-d)_+>0$. This edge is feasible. Two edges sharing an endpoint form a feasible triple. Indeed, for ordered costs $a\le b\le c$, either the edge $(b,c)$ satisfies $b+2c\le1$, or the edges $(a,b),(a,c)$ satisfy $a+2c\le1$.

For a feasible triple $D$ we have $L_D=(U(D)-1-d)_+\le e_{ij}$ for each edge $(i,j)\subset D$, since the remaining label satisfies $u_k\le1$. When $L_D>0$, the pair of cheapest labels is an edge: its cost meets $c_i+2c_j\le c(D)$ and removing the third price, at most one, leaves pair price above $d$. Hence
$$
 a_D=\sum_{e\in E,\,e\subset D}e_{e}-L_D\ge0.
$$
Define
$$
 G_u=\sum_{e\in E}e_{e}y_e-\sum_{D\ \text{a feasible triple}}a_D y_D.
$$
On feasible triples this equals $L_D$. On masks of rank at most two, $G_u$ is nonnegative as required. All coefficients have absolute value at most three.

## Target budget

On an arbitrary mask $B$ form the intersection graph of its edges from $E$. Two nodes are adjacent if the original edges meet. Each adjacent pair belongs to the clique of edges of a feasible triple $D$. Replace each clique of at least two nodes by a star centered at a node of minimum weight. Weight each star edge by the larger of its endpoint weights. Its total is the sum of node weights minus their minimum, bounded by $a_D$ using $L_D\le\min e_e$.

These stars preserve the connected components. Root a spanning tree in each component at a node of maximum weight. Each tree edge pays at least its child's weight. All triple deductions therefore cover the total edge weight less one maximum per component. Distinct components use disjoint original vertices. With $k\ge1$ components and maximum edges $e_1,\dots,e_k$,
$$
 G_u(B)\le\sum_{j=1}^k e_{e_j}
 =\sum_{j=1}^k\sum_{i\in e_j}u_i-kd
 \le U(B)-d.
$$
When there are no edges, $G_u=0$. Thus $G_u\le(U-d)_+$, and adding the linear polynomial for $g_i$ proves the claim.

## Higher ranks

For a mask $B$ of arbitrary feasible rank satisfying $W(B)>1+d$, greedily split its labels into two blocks by decreasing cost, putting each next label into the lighter block. Each block $C$ satisfies $2c(C)-\min_{i\in C}c_i\le c(B)$: just before its last addition, the other block has cost at least $c(C)-\min_{i\in C}c_i$. Some block has price above $d$. An inclusion-minimal such subblock still satisfies this balance condition. Two balanced subblocks sharing a label have feasible union, giving candidate roots at higher rank. Retaining only one maximum root per component does not cover the residual. Several disjoint roots would have to be paid together while keeping the polynomial support feasible. For example, with four feasible labels of cost $0.24$ and price $0.8$, and $d=1$, the balanced winning roots
are pairs. They form one component of maximum root excess $0.6$, whereas the source excess is $1.2$.

The local inequalities and a finite grid are checked in `RankThreeKnapsack.lean`.
