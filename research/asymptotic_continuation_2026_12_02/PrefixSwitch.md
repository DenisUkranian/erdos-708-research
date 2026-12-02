# A common certificate for penultimate-band parity

Let a finite, linearly ordered set of labels have costs $x_i\in(0,1]$, in increasing order with ties broken once, and prices $w_i\in[0,1]$. Set $x(B)=\sum_{i\in B}x_i$ and $W(B)=\sum_{i\in B}w_i$. A mask is feasible if $x(B)\le1$. A feasible mask $B$ of size at least two is a boundary mask if $x(B)+x_r>1$ for its penultimate label $r$.

Suppose there is a cost cutoff separating low and high labels such that the cardinality parity of every boundary source mask depends only on the band of its penultimate label. The two bands can have different parities. Require also that on each feasible source mask with both bands present the two labels on either side of the band transition have combined price at most one. Then, for every $d\in[0,1]$, there is one polynomial $G$ supported on feasible nonconstant inclusion monomials such that
$$
 G(B)\le (W(B)-d)_+ \quad\text{on every mask},\qquad
 G(B)\ge (W(B)-d-1)_+ \quad\text{on every feasible source mask}.
$$
The price condition holds if all $w_i\le1/2$. The proof also gives a weaker condition involving the previously charged load at the transition. The source law may be supported on any collection of feasible masks satisfying these assumptions. If all feasible masks satisfy them, the coefficient bound $3^{|S|}$ follows from Boolean inversion as in [MomentRoute](MomentRoute.md).

## Guarded arbitrary prefix schedules

Write $f(u)=(u-d)_+$ and $F_q(u)=f(u+w_q)-f(u)$. The function $F_q$ is nonnegative, nondecreasing and bounded by $w_q$. Let $\chi(D)\in\{0,1\}$ be a charge rule on ordered masks independent of the root $q$, charging the empty mask. For a charged nonempty $D$, let $D^-$ be its longest proper charged initial segment. Its nonnegative coefficient at root $q$ is
$$
 a_{q,D}=F_q(W(D))-F_q(W(D^-)).
$$
Add the baseline $\sum_q F_q(0)y_{\{q\}}$.

For $D$ strictly preceding $q$, set $r=\max D$ and $E=\{i<r:i\notin D\}$. Use the term at $D,q$ only when the residual budget $R=1-x(D)-x_q$ is nonnegative and $x_i\le R$ for all $i\in E$. The term is $a_{q,D}y_{D\cup\{q\}}H_R(B\cap E)$, where $H_R$ is the guarded lower emptiness polynomial from [ParityHinge](ParityHinge.md). Thus $H_R\le1_{\varnothing}$ everywhere, $H_R(\varnothing)=1$, and on feasible nonempty $S$ it is zero unless $|S|$ is even and $x(S)+\min_{s\in S}x_s>R$, in which case it is $-1$. All expanded monomials fit the budget.

On any target mask, the true supported prefix terms, with the baseline, are at most $F_q(W(B_{<q}))$ by telescoping among charged prefixes. The false terms are nonpositive. Summing over $q$ proves the target upper bound.

On a feasible source $B$, a true charged prefix automatically passes its guard unless $q$ is last and $D$ consists of all its predecessors. Indeed a spare later than $\max D$, outside $D\cup\{q\}$, is at least as expensive as all forbidden labels. Even the exceptional prefix passes when $B$ is nonboundary, since then the spare budget is at least the penultimate cost. For a false term to be negative on $B$, its omitted set $S=B\cap E$ must be even and lack a cost spare. Therefore no unused label later than $\max D$ is possible. This forces $q$ to be last, $r=\max D$ to be penultimate, and $|D|\equiv |B|-1\pmod2$. It also forces $B$ to be boundary as $\min x(S)\le x_r$.

Now charge each nonempty $D$ exactly when $|D|\bmod2$ equals the boundary parity prescribed by the band of $\max D$. Thus the exceptional true prefix on a boundary mask is never charged and no false negative terms occur. The rule is root-independent even if the bands prescribe different phases.

## The cost of delaying a run

For a feasible source mask in its fixed order, write $W_j$ for the load through index $j$. Its charged lengths partition the full list into blocks between consecutive charges, with a possibly truncated final block. If the block begins after length $c$ and ends at $r$, all preceding prefixes for the roots $j=c+1,\dots,r$ have the same last charged length $c$. Write $a=d-W_c$ and $S=\sum_{j=c+1}^r w_j$. The sum of the true increments lost in this block is exactly
$$
 (S-a)_+-(-a)_+-
       \sum_{j=c+1}^r\big((w_j-a)_+-(-a)_+\big).
$$
It is zero unless $W_c<d<W_r$, so at most one block contributes. On the crossing block it equals $\sum_j\min(w_j,a)-a$, at most $S-\max_j w_j$, and hence at most $\sum_{j=c+1}^{r-1}w_j$. This last-root estimate also follows from the 1-Lipschitz property of the increment.

Within each band, skipped lengths are isolated. At the band transition either the phase continues, both adjacent lengths are charged, or the two successive lengths on either side are skipped. Thus the crossing block has total loss at most one by the transition-price assumption. When two labels are skipped and a third closes the block, the loss is also at most $2a$. So the assumption on those skipped prices can be replaced by the condition that the previous charged load is at least $d-1/2$ whenever their sum exceeds one. The resulting source polynomial value is nonnegative because there are no negative false terms. Its loss from $f(W(B))$ is at most one, giving the claimed source bound.

## The published convex-mixture obstruction is covered

Consider all labels of costs .09 and .10, with any multiplicities. No feasible mask has rank twelve. Every rank eleven mask has at most one .10 label and therefore a .09 penultimate label. Ranks at most nine are nonboundary. Rank ten with penultimate cost .09 has at most one .10 label, hence total cost at most .91 and is nonboundary. Thus boundary masks prescribe odd for a .09 penultimate label and even for .10. These phases can occur at the same last label. With all prices .45 the switch loss is at most .90, giving a common polynomial covering the entire complexity of additive masks, including both distinguished masks of the convex-mixture obstruction.

More generally, choose $m\ge3$, upper band endpoints $a=(m-1)/m^2$ and $b=1/m$, and use two sufficiently narrow bands with these upper endpoints. The lower endpoints $a_-,b_-$ can be chosen to satisfy $(m+2)a_->1$ and $(m-1)a_-+2b_->1$. Feasible masks have rank at most $m+1$, with at most one high label at rank $m+1$. Ranks below $m$ are nonboundary. At rank $m$, low penultimate implies one or no high label, and $ma+b=1$ gives the nonboundary property. Hence the two bands prescribe parities $m+1$ and $m$, respectively, with arbitrary label multiplicities. If $m$ is even and all low-band prices are at least $1/2$, the alternative transition condition holds for all $d\le1$. Double skips require at least two low labels and there is a nonempty previously charged low prefix.

The general case with boundary parities varying inside a penultimate band or among masks with the same penultimate remains unresolved by this certificate. Lean checks the increment bounds, the late crossing loss budget, the contradiction of false-prefix parity, and the arithmetic classification for costs .09/.10. The tree construction is written above.
