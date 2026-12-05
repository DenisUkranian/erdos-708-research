# A finite strict bound at the dense endpoint

**Theorem.** For every even integer $M=2n$ with $n\ge1$, every set $A\subseteq[2,M]$ of size $n$, and every interval $I$ of $M$ consecutive positive integers, some position can be deleted from $I$ while preserving divisibility by $\prod_{a\in A}a$. Thus $\tau(A,I)\le2n-1$ at every such length. For $M<2n$, the entire interval already gives the strict bound by elementary prime-power counts. A wholly negative interval reduces by reflection, and a zero position suffices if the interval contains one.

## A union bound in the canonical interval

Let $D$ be a nonempty finite set of pairwise coprime integers in $[2,M]$. Write $m_d=\lfloor M/d\rfloor$, $F=\sum_{d\in D}m_d$, and $X(t)=\#\{d\in D:d\mid t\}$ for $1\le t\le M$. We claim

$$
 M\sum_{t=1}^M X(t)(X(t)-1)<F^2.
$$

Consider a pair $d<e$ in $D$. Put $m=m_d$, $r=M-dm$, so $0\le r<d$. Coprimality identifies the number of common multiples as $\lfloor M/(de)\rfloor=\lfloor m/e\rfloor$. Furthermore $\lfloor M/e\rfloor\ge d\lfloor m/e\rfloor$. Hence

$$
 M\lfloor M/(de)\rfloor-m\,m_e \le r\lfloor m/e\rfloor.
$$

Allocate the excess for both ordered pairs to their smaller modulus $d$. The sum of the positive excesses allocated to $d$ is at most $2rm\sum_{d<j\le m}1/j$, where $j$ runs over all integers. If $m\le d$, this is zero, strictly below $m^2$. If $d<m\le2d$, then $\sum_{d<j\le m}1/j<(m-d)/d\le m/(2d)$. If $m>2d$, the first $d$ terms sum to less than 1, and the remaining terms sum to at most $(m-2d)/(2d)$, again giving a total strictly below $m/(2d)$. Thus in every case the allocated positive excess is strictly less than $m^2$.

The integer versions of the cross-term and row-sum estimates are [verified in Lean](DenseVarianceArithmetic.lean). The conversion to a removable position below is a written proof.

Summing over $D$ pays all off-diagonal excesses from the diagonal sum $\sum_d m_d^2$, proving the claim. Cauchy-Schwarz therefore gives

$$
 \left|\{1\le t\le M:X(t)>0\}\right|
 \ge \frac{F^2}{\sum_t X(t)^2}
 >\frac{MF}{M+F}.
$$

An optional sharper telescoping estimate for $m>d$ follows from $2d/j\le1+d^2/[j(j-1)]$ for $j>d$. Summing gives $2d\sum_{j=d+1}^m 1/j\le m-d^2/m$.

## Counting the positions whose deletion can fail

Let $U=[1,M]\setminus A$. For each prime $p\le M$ put $C_p=\sum_{u\in U}v_p(u)$. List the $M$ positions of $I$ in order of decreasing $p$-valuation, breaking ties arbitrarily. Replace the valuation assigned to the $k$th position in this order by the $k$th largest $p$-valuation in $[1,M]$. Denote the resulting value at $b$ by $v'_p(b)$. This replacement only lowers valuations, since every level $p^j$ occurs at least $\lfloor M/p^j\rfloor$ times in $I$. It gives exactly that many positions with $v'_p(b)\ge j$ for every $j\ge1$ and exactly $C_p$ units of total valuation above the demand of $A$. The ordering may be different for each prime.

Consequently a site $b$ can fail the normalized demand when deleted only if $v'_p(b)>C_p$ for some prime $p$. Write $d_p=p^{C_p+1}$. Exactly $\lfloor M/d_p\rfloor$ sites fail for this prime, including zero sites when $d_p>M$. The moduli $D=\{d_p:d_p\le M\}$ are pairwise coprime. No $u\in U$ is a multiple of $d_p$, since $v_p(u)\le C_p$. Thus the union of their multiples in the canonical interval lies in $A$ and has size at most $M/2$. If $D$ is nonempty, the preceding union bound forces $F<M$. For $D$ empty this is immediate with $F=0$. Even counting a site once per prime for which it fails, fewer than $M$ sites can fail. Delete a site outside that union of failures. The retained normalized valuation sums dominate the demands; the original valuations are at least as large.

The argument proves a product cover. Total normalized valuation at a prime suffices for divisibility and may count several units at one site.

## A sufficient test for deleting several sites

Let $1\le t\le M$ be an integer, with arbitrary source size $n$. Define
$$
 F_t=\sum_{p\le M}\left\lfloor\frac{M}{p^{\,\lfloor C_p/t\rfloor+1}}\right\rfloor .
$$
If $F_t\le M-t$, there are at least $t$ sites satisfying $v'_p(b)\le\lfloor C_p/t\rfloor$ simultaneously at every prime. Any $t$ such sites can be deleted, spending at most $C_p$ units at every prime. This gives an $(M-t)$-position cover. At $M=2n$ the preceding proof guarantees the test for $t=1$. For larger $t$ the displayed inequality is a condition on the source.
