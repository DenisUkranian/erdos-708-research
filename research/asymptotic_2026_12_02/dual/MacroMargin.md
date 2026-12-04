# A strict margin above unit reciprocal mass for macroscopic primes

**Theorem.** In the [arithmetic theorem](ReciprocalMass.md) allowing arbitrary prices on $p\le y=M^{o(1)}$, the condition on exterior reciprocal mass may be replaced by
$$
 \sum_{p>y:\,w_p>0}1/p\le 1+\delta_R+o(1),
 \qquad \delta_R=10^{-7}100^{-R},
$$
provided all minimal roots in every relevant slice have at most $R$ labels for fixed $R$. For example, each nonzero exterior price may be at least a fixed $\beta>0$, in which case take $R=\lceil1/\beta\rceil$. When $d=1-t<\beta$ each capped price equals $d$, so roots are singletons. When $d\ge\beta$ deleting any label leaves the root price below threshold $a\le d\le1$, giving $(|D|-1)\beta<1$. The same full hinge comparison follows with error $o(M)$, uniformly in shifts in this class. One may choose $y\to\infty$ by increasing it to $\max(y,\log M)$.

Use the notation of the finite rooted construction. In the majorant replace $Q(m)$ by $Q_*(m)=Q(m)-\binom m4$. The polynomial $Q_*(m)$ still bounds the indicator of nonemptiness and the number of antichain members of size at least two contained in $m$ points. For $m\le3$ this is the previous bound. For $m=4$ we have $Q_*=8$, and for $m=5$ we have $Q_*=20\ge16$. For $m\ge6$ we have $Q(m)=1+(m-2)2^{m-2}$ and $\binom m4\le2^{m-1}$ by matching subsets differing in one fixed label. Thus $Q_*(m)\ge2^{m-1}$ bounds the size of any antichain. The coefficients retain a common absolute exponential bound.

For a root $D$ with anchor $i$ write $L=D\cup\{i\}$ and $T=M/\prod_{p\in L}p$. The individually compatible remaining labels are $p\le T$. Let $b$ be their reciprocal mass and $b_S,b_T$ the portions arising from singleton differences $S_D$ and their complement $T_D$. When $T$ also occurs as an index, $b_T$ denotes the label family and unsubscripted $T$ denotes the numerical budget. Set $\eta=(K-1)_+$ where $K$ is the reciprocal mass of all exterior labels. For $K\le1.01$ the reciprocal cost of the root bracket in units of $r(L)$ is at most $e^K\eta$ by the earlier pair count $(q+1)e_{q+1}\le b e_q$. We now also subtract $e_4$. More precisely one may subtract the following further quantity:
$$
 D_3=\sum_{\substack{p<q\in T_D:\ pq\le T}}\frac1{pq}
        \sum_{\substack{r\in T_D\setminus\{p,q\}:\ r\le T,\ pqr>T}}\frac1r .
$$
Indeed $3e_3\le b_T e_2-D_3$, so the bound $e^K\eta-e_4-D_3$ follows by the same summation. For $b<0.99$ the original bracket estimate gives upper bound $-0.01$ instead.

For $b_S\le0.08$ the root bracket saves at least $\gamma=10^{-6}$ relative to $e^K\eta$ when $M$ is sufficiently large. It suffices to treat $b\ge0.99$, so $b_T\ge0.91$ and $T\ge y$. Split compatible labels $T_D$ according to $s_p=\log p/\log T$ into $s_p\le1/4$, $1/4<s_p\le1/2$ and $1/2<s_p\le1$. Each of the last two bands has mass at most $\log2+o(1)$ uniformly in $T$ by Mertens, since its primes are at least $y\to\infty$. If the first has mass $\ge0.1$, any four of its labels are compatible, giving $e_4\ge0.1^4/24-o(1)>\gamma$, with diagonal correction $o(1)$ by $\max_p 1/p\to0$. If the first has mass less than $0.1$, the middle and upper bands each have mass at least $0.91-0.1-\log2-o(1)>0.1$. Any two distinct middle labels are compatible but their product with an upper label exceeds the budget. Hence $D_3\ge0.1^3/2-o(1)>\gamma$. This proves the saving in every case.

Independently put each label into an auxiliary set with probability $\lambda=1/100$. Within each root family order the roots contained in this set first, with arbitrary order in each block. If the given root $D$ is contained in the set, so are all earlier roots. Singleton differences can then occur only among chosen labels outside $D$. Conditional on $D$ their expected reciprocal mass is at most $\lambda K$. By Markov, the conditional probability of $b_S\le0.08$ is at least $1-\lambda K/0.08>0.8$. Thus each fixed root has probability at least $0.8\lambda^{|D|}\ge0.8\lambda^R$ of satisfying the required bound on $b_S$. The root family, integral weights $r(L)$ and admissibility conditions are independent of the random choice.

The expected reciprocal root bracket in normalized units is at most
$$
 e^K\eta-0.8\gamma\,100^{-R}\le0
$$
for $K\le1+10^{-7}100^{-R}+o(1)$ and large $M$ since $e^{1.01}<3$. Averaging the polynomials preserves the coefficient bounds and both pointwise inequalities. This proves the local claim uniformly in arbitrary small prices $t$. Truncate positive powers and transfer the small profile as in the theorem on $y=M^{o(1)}$ to get the arithmetic formula. On a conditional slice with another residual budget, replace $M$ in $T=M/\prod_{p\in L}p$ by that budget. The same Mertens estimates are uniform.

## Local strengthening

It suffices to bound the reciprocal mass of extensions of each minimal set that occurs. For each $L=D\cup\{i\}$ define
$$
 b_L=\sum_{p\notin L:\,p>y,\,w_p>0,\ p\prod_{q\in L}q\le M}\frac1p .
$$
Replace the total mass condition by $K\le K_0$ for any fixed $K_0$ together with $b_L\le1+\delta_R+o(1)$ for all $L$, with uniform error in the last condition. Each permissible extension in the signed bracket uses only labels compatible with $L$, so the previous bounds apply with $e^{b_L}(b_L-1)_+$ in place of $e^K(K-1)_+$. In Markov's estimate conditional on $D$ lying in the selected set, only compatible labels outside $L$ are counted. Their expected reciprocal mass is at most $\lambda b_L$. For the negative correction use the same split of these labels according to $\log p/\log T$. After averaging, each root bracket is nonpositive. Condition $K\le K_0$ bounds the sum of absolute reciprocal moments in polynomial transfer. The other inequalities and order of limits are unchanged.

## An averaged condition on extensions

For $K\le K_0$ some individual sets may have a large extension mass. Take $\lambda=1/(100\max(1,K_0))$. For a fixed slice $t$ let $\int\sum_L$ denote the sum over anchors $i$, the integral over $0<u\le v_i$ and the sum over roots $D\in\mathcal F_i(u)$. Put $r(L)=1/\prod_{p\in L}p$. The construction gives
$$
 \mathcal R(V_t-H_t)
 \le\int\sum_L r(L)
       \left[e^{b_L}(b_L-1)_+-0.8\cdot10^{-6}\lambda^R\right].
$$
For every $b_L\le K_0$ the pair-moment bound is at most $e^{b_L}(b_L-1)_+-e_4-D_3$. At $b_L<0.99$ the original bracket is at most $-0.01$. For $b_L\ge0.99$ and $b_S\le0.08$ we have $b_T\ge0.91$, and the logarithmic cost bands give $e_4+D_3\ge10^{-6}$. Conditional on $D$ being included, the expected $b_S$ is at most $\lambda b_L\le0.01$, so the saving holds with probability at least $0.8\lambda^R$ for each root. Linearity of expectation gives the formula. For the hinge comparison it suffices that the right-hand side be nonpositive after averaging over the small-profile law. Establishing this sign for every price vector remains open.
