# Erdős 708 in mathematical prose

The proved asymptotic is $g(n)=(2+o(1))n$. The upper bound is due to @begcdn, with OpenAI Codex assistance. The lower bound is classical. The exact statement $g(n)\le2n$ for all $n$ is open. [Problem, notation and proof status](../../STATUS.md).

The [short article](../article_2026_12_04/) presents an analytic route and the assembled Lean statement $g(n)/n\to2$.

## The proof in brief

For the lower bound, choose $k$ distinct primes in $[P,4P/3)$ with $k(k+1)/2\ge n$. Such a band exists for any $k$. A uniform bound on the number of primes in successive geometric bands would make $\sum_p1/p$ converge. Take any $n$ distinct products of two chosen primes, allowing squares. Around $N=\prod_p p^2$ center an interval of length $M$, the greatest source product. Each noncentral position carries at most one unit of valuation from the chosen primes. Otherwise a product of two chosen primes would divide its nonzero distance to $N$, which is less than $P^2$. The central position supplies $2k$ units and the demand is $2n$. Hence every cover uses at least $2n-2k+1$ positions. Choosing the least such $k$ gives the lower asymptotic. [Independent Lean proof by cross-products](../article_2026_12_04/LowerIndependent.lean).

For the upper bound, price each prime valuation at $w_p\in[0,1]$ and write $X(x)=\sum_p w_p v_p(x)$. Linear programming makes the fractional covering cost the maximum of
$$
\sum_{a\in A}X(a)-\sum_{b\in I}(X(b)-1)_+.
$$
The source sum is at most $2n+\sum_{x\le M}(X(x)-2)_+$. It therefore suffices at positive density to compare the two excess sums with a uniform $o(M)$ error. The positive-density proof constructs one polynomial in divisibility indicators, above the source excess on feasible masks and below the target excess on all masks. Its monomials correspond to squarefree products at most $M$. For a bounded reciprocal-mass prime pool, the number of supported products is $o(M)$, so the bounded floor discrepancy per product transfers the polynomial. Prime powers and the other weights are handled by truncation, a periodic load, and a second-moment estimate. The [upstream proof map](begcdn.md) gives the finite certificate and the analytic reductions.

Rounding an optimal fractional cover adds at most one position per active prime. This is $o(n)$ at positive density. When $n/M$ tends to zero, the sparse proof isolates a core supported on primes at most $4n$, rounds it with an $o(n)$ loss, and restores each omitted source row using at most two more positions. Every sequence of densities has a convergent subsequence, so these two regimes exhaust the upper asymptotic. [Verified asymptotic and exact target statement](../external_asymptotic_2026_12_04/).

## Read the Lean arguments without Lean syntax

| Source | Guide |
| --- | --- |
| @begcdn's pinned upper asymptotic proof and replay files (74) | [Upstream proof map](begcdn.md) |
| The current project Lean modules (12) | [Current proof map](../formalization_2026_12_04/HUMAN_PROOF.md) |
| The earlier Lean files retained by this repository (102) | [Historical module map](archive.md) |
| Chen Zhisui's alternative route (11) | [Occupancy proof map and remaining hypotheses](chen.md) |

[Proof simplification and the exact question](exact-outlook.md) · [Justin Sun Prize scope and attribution](prize.md).
