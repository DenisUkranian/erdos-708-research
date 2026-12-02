# Audit of the vanishing-density case

Write \(L=\log M\), \(D=\log L\), and \(t=\log(M/n)\), and assume \(n,t\to\infty\). Three overlapping written results cover the vanishing-density chain.

| Range | Input |
| --- | --- |
| \(t\le D\) | [Slow-deficit proof](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-slow-density-and-fixed-gap.md), dual range \(t\le2D\). |
| \(D<t\le L/4\) | [Capped full atoms](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-capped-prime-power-atoms.md), dual range \(t/(\log D)^2\to\infty\), \(t\le0.30L\). |
| \(t>L/4\) | [FIVE_QUARTERS with \(\varepsilon=1/12\)](https://github.com/DenisUkranian/erdos-708-research/blob/3fd612108a19e49823f31b7241fd3f47232213af/research/sparse_threshold_2026_11_26/FIVE_QUARTERS.md), since \(t>L/4\) implies \(M>n^{4/3}\). Level cover implies product cover. |

The more complicated triple-transfer theorem is unnecessary for this implication.

## Rounding in the first two ranges

Peel rows divisible by \(p>4n\). Such primes are unique per row and have exponent one since \(n\ge M^{3/4}\). Let \(n_0\) be the remainder count. On subsequences with \(n_0=o(n)\), the uniform linear bound supplies a cover of the remainder with \(o(n)\) points. If its maximum drops, take a subinterval of that length inside \(I\). On subsequences with \(n_0/n\) tending to a positive limit, \(t_0=t+O(1)\) for the original \(M\). In the slow range \(t_0\le2D\) eventually. In the intermediate range \(t_0/(\log D)^2\to\infty\) and \(t_0\le0.30L\) eventually.

For the remainder solve the finite LP minimizing \(\sum_bu_b+\sum_ps_p\) with constraints \(\sum_bv_p(b)u_b+s_p\ge d_p\), \(u_b\in[0,1]\), \(s_p\ge0\), \(p\le4n\), where \(d_p\) is the remaining valuation demand. Its dual prices are in \([0,1]\) because each slack costs one. Eliminating upper-box dual variables gives the usual hinge objective. The relevant dual theorem bounds the LP cost by \(2n_0+o(n)\). A basic optimum has at most \(\pi(4n)\) strictly fractional \(u_b\). Otherwise the corresponding columns are linearly dependent and a small perturbation in both directions preserves feasibility, contrary to extremality. Round these sites up at \(o(n)\) cost. The remaining integer valuation deficit at prime \(p\) is at most \(\lfloor s_p\rfloor\), and can be repaired with at most that many unused multiples of \(p\). Their total capacity is guaranteed by the full interval's valuation dominance.

Restore each peeled row \(ph\) by a fresh multiple of \(h\), of which there are at least \(\lfloor M/h\rfloor\ge p>4n\). The total selection throughout is at most \(2n+o(n)<4n\). If its \(p\)-factor is still needed, add an unused multiple of \(p\) by full interval valuation dominance, after accounting for all previously restored rows. Thus each peeled row costs at most two positions. Arbitrary sequences follow by the contradiction subsequence principle, splitting first among the three ranges and then taking a limit of \(n_0/n\).

## Scope of the audit

I reviewed the cap reduction, rarity pools, greedy two-block geometry, exact valuation compatibility and common-root intersection bounds, as well as the two short-quotient estimates. In the slow range, ordering both labels in a short pair avoids the costly denominator-bin sum. In the final payment step, the large-rare increment and the saturated and unsaturated first-small-rare profile hinges are disjoint. The same actual target penalty used to bound exceptions during pruning is not counted as an additional payment.

I also reviewed the simpler sparse theorem's heavy unitary extraction, record estimates, screened quotient list sizes and separation, main-list collision cost, and prime-power repairs. I did not find a gap under the cited linear-sieve assumptions.

Lean 4.30.0 checks the exact cap hinge identity, range split and exponent margins, and restored-row budget in SparseAudit.lean. The analytic inputs retain written proofs.
