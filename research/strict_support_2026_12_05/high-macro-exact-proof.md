# Exact covers with arbitrary small parts when the remaining factor count is high

Write $L=\log M$ and $w=\log L$. There is an absolute $K>0$ with the following property. Fix an absolute $\delta>0$ small enough and put
$$
 Y=\exp(L^{1-\delta}),\qquad
 T=\sum_{p>Y,\ j\ge1,\ p^j\le M}p^{-j}=\delta w+o(1).
$$
For every sufficiently large $M$, suppose $A\subseteq[2,M]$ has $n\ge2$ rows such that each row satisfies at least one of these two conditions:
* It has at most $w/3$ distinct prime factors in total.
* It has more than $K(T+1)$ distinct prime factors greater than $Y$.

Then every interval of length $M$ has a layerwise cover using at most $2n-2$ positions. In particular, the condition holds whenever each row has at most $w/4$ distinct primes at most $Y$, by taking $K\delta<1/12$.

The first range uses the existing [growing rank proof](../exact_2026_12_05/rank-bounds.md). Its three interval parts may all lie in one fixed positive fraction of $I$: the written counts of available quotients and candidate unions lose fixed constant factors, and both Hall comparisons have an asymptotically growing margin. This permits separate placement for the second range. Reserve two rows at the outset as in the rough proof, forbid their positions in both matchings, defer individual full powers as appropriate, and carry out the final repair in the whole interval.

For the second range only, write $a=h a_1$, where $h$ consists of all full powers with base at most $Y$. Distribute the $k>K(T+1)$ remaining full powers into random balanced bins conditioned on the largest two landing in different bins. Attach the entire $h$ to the bin containing the largest remaining full power. Each bin takes its largest power above $Y$ as its head. As in the [rough matching proof](rough-exact-proof.md), match primary tickets separately by head, and back up each ticket after dropping its head. There are four disjoint high-rank parts reserved as a fixed positive fraction of the entire interval for primary/backup with/without $h$. When $h=1$ the ticket still uses the pool designated for the first bin.

For a fixed ticket modulus $d$, put $N=M/d$ and $s=\lfloor k/2\rfloor-1$. Whether the head is dropped or retained, the quotient contains the other bin and its at least $s+1$ powers. Hence $N\ge Y^{s+1}$. Moreover every specified macro-body power is at most $N/Y^s$: the opposite bin contains a head at least as large as that power, along with at least $s$ other powers exceeding $Y$. These inequalities do not require any bound on $h$ other than $a\le M$.

Put $V=\prod_{p\le Y}(1-1/p)\asymp1/\log Y$. For types carrying $h$, require the candidate quotient to have no prime divisor at most $Y$, and count source quotients subject to the same restriction. If a rough quotient contributes to a fixed type it has at least $s$ distinct macro-bases. The nonnegative multiplicative mean-value estimate in Chen's Section 3 gives
$$
 \#\{v\le N:v\text{ is }Y\text{-rough},\ \omega(v)\ge s\}
 \ll 2^{-s}\frac{N}{\log(2N)}\prod_{Y<p\le N}(1+2/(p-1))
 \ll VN\exp(O(T+1))2^{-s}.
$$
The estimate follows by taking $f(p^a)=0$ for $p\le Y$ and $f(p^a)=2$ otherwise, bounding $\sum_{v\le N} f(v)$, and dividing by $2^s$. For types without $h$, the source need not be rough. The squarefree expansion of $2^{\omega_{>Y}}$ similarly gives the bound $N e^T2^{-s}$. For either type do not impose remaining source restrictions. The balanced bin probability and at most $k$ choices for the missing head are as in the rough proof. Thus the expected load is at most
$$
 NV_* (1+k)^{O(1)} \exp(O(T+1))\,2^{-s-k},
$$
with $V_*=V$ or $1$ according as $h$ is carried or absent. Here an $h$-carrying type records its exact value $h$, even for backups, so its quotients always are rough. The factor $2^{-k}$ from the bin probability is independent of this quotient counting.

For $h$-carrying tickets, apply the one-dimensional fundamental sieve uniformly to the quotient segment of length $\asymp N$ to get $\gg VN$ rough positions. For no-$h$ tickets no sieve is required, giving $\gg N$ raw positions. In each case removing nonexact macro-base powers loses at most $k(O(N/Y)+O(1))=o(V_*N)$, and the two deleted seats are negligible. To bound the mean number of extra macro-bases, only primes $Y<p\le N/Y^s$ are relevant. For each of these, the new quotient segment of length $\asymp N/p$ is long enough for an upper rough sieve bound $O(VN/p)$ when $h$ is carried. This holds since $N/p\ge Y^s$, and $s$ tends to infinity. Without $h$ the corresponding ordinary divisibility count is $O(N/p)$. Summing and dividing by the exact-candidate count bounds the mean number of extra bases by $O(T+1)$. [Sieve and mean-value estimates as used in Chen's Section 3](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex#L99-L132)

Use the first-selected-bases weight with probability $1/2$ and rank weight $1/(r(r+1))$ exactly as in the rough proof, considering only macro-bases. Different $h$ values have disjoint candidate sets in the $h$-carrying pools, by their exactness requirement. Thus the weight descriptions remain valid for both primary-by-head and combined backup pools. Jensen bounds total weight from below by $c NV_*(1+r)^{-2}2^{-r}\exp(-C(T+1))$. As $s,r=k/2+O(1)$, an absolute sufficiently large $K$ makes this exceed four times expected demand. The minimum weight is larger than any power of $\log M$ by $N\ge Y^{s+1}$, even after the factor $V$. Therefore the simultaneous Chernoff and Hall arguments apply.

At shared primary positions the macro-heads and the smallest head's macro-body have disjoint bases, and the retained body additionally registers $h$ in the carrying pool. All other bodies move to their distinct backups, where each also supplies its own $h$ if required. The two primary classes occupy disjoint interval parts. Thus the small part has been paid once at a distinct position for each high-rank row, with the same two-ticket budget as before. Low-rank registrations occupy their own parts. A prime-wise layer repair after merging all registrations then gives the announced bound.
