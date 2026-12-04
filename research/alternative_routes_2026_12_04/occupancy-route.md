# An alternative proof chain through residue occupancy

Chen Zhisui's December 4 manuscript gives a route to the coefficient-two upper bound through conditional matching and a comparison of counts of prime divisors. This note records how its positive-density argument joins the previously audited vanishing-density results. The dense argument and its computational certificate are due to Chen Zhisui. [Manuscript at the audited revision](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex).

## Positive density

Let $A\subseteq[2,M]$ have size $n$, and let $I$ be an interval of $M$ consecutive positive integers. Use prices $0\le w_p\le1$ and the valuation load
$$
W(x)=\sum_{p\le M}w_p\min(v_p(x),\lfloor\log_p M\rfloor).
$$
The dual of the fractional product-cover problem involves the excess $(W-1)_+$ on $I$. Section 4 of the manuscript reduces a fixed positive-density counterexample to a fixed positive gap in the comparison
$$
\mathbb E_{[1,M]}(W-2)_+\le \mathbb E_I(W-1)_+ + o(1).
$$
A fractional optimum rounds upward at a cost of at most $\pi(M)=o(n)$ at fixed positive density. The proof then uses two separate transfers that charge against one target budget.

1. **Conditional matching after two deletions.** Lemma 5.1 matches all but $o(N)$ integers in a canonical quotient interval $[1,N]$ to distinct positions in an arbitrary interval of the same length. Each match preserves every valuation unit except at most two. The matching preserves a prefix of the increasing list of full prime powers. Candidate sets are nested by prefix. The sieve bound on the target supplies enough sites for each prefix after discounting source rows that have fewer than two remaining factors. Matching the deepest prefixes first makes all earlier uses of a target site count against the corresponding source capacity. Passing to the quotients of multiples of $p^j$ preserves that designated unit. Section 7 uses this transfer for the nondecreasing charges allocated to each retained unit.

2. **Occupancy after marking companions.** For a designated price $b>1/2$, write $u=1-b$ and $c=b-1/2$. Mark all other high-price units and mark a low-price base of price $v\le1/2$ with probability $(v-u)_+/c$. Layers of the same base share their mark. In a quotient residue class, the canonical side charges a fraction $\phi(k)=1_{\{k\ge3\}}+(2/3)1_{\{k=2\}}$ when $k$ companions are marked. The source occupancy charge is $c\phi(k)$ and the target occupancy charge is $c$ when it has at least one marked companion. The critical estimate compares these two averages uniformly in the shifted interval. The witness bound in Section 6.3 ensures that the marked families have intensity at most $2171/1000$. Below intensity $3/2$ the comparison follows from first and second moments.

For $3/2\le\lambda\le17/10$, the [analytic occupancy bound](occupancy-analytic-range.md) gives the required inequality without a box calculation. The original finite certificate supplies the remaining range. For intermediate intensity the Selberg sieve bounds the target probability of **no** marked prime by $G^{-1}+o(1)$. Here $G$ is the limiting sum of reciprocal products of distinct marked primes whose total logarithmic cost is at most $1/2$, with the empty product included. If $P_j$ is the canonical probability of $j$ marked primes, Section 6.2 certifies
$$
 G(P_0+P_1+P_2/3)\ge 1+2^{-12}.
$$
Since $P_0+P_1+P_2/3$ is the canonical complement of the charge, the positive margin makes it larger than the target empty-event bound. The gap before the limiting errors is at least $2^{-12}/G\ge 2^{-12}e^{-2171/1000}$. Section 7 combines this with the retained-unit charges. The resulting lower bound on the transferred charges pays the canonical excess. The target pays both components from separate shares of its pointwise excess. This gives the desired comparison for every potential fixed-gap witness.

## Vanishing density and assembly

The earlier sparse audit supplies the following three ranges. Put $L=\log M$, $D=\log L$, and $t=\log(M/n)$.

| Range along $n/M\to0$ | Written input |
| --- | --- |
| $t\le D$ | [redlydi's slow-deficit estimate](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-slow-density-and-fixed-gap.md) |
| $D<t\le L/4$ | [redlydi's capped prime-power atoms](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-capped-prime-power-atoms.md) |
| $t>L/4$ | [The five-quarters bound with $\varepsilon=1/12$](https://github.com/DenisUkranian/erdos-708-research/blob/3fd612108a19e49823f31b7241fd3f47232213af/research/sparse_threshold_2026_11_26/FIVE_QUARTERS.md) |

The audit includes the rounding and restoration of rows with large prime factors in the first two ranges. It gives $2n+o(n)$ along every vanishing-density sequence with $n\to\infty$. This implies `SparseUpper` in the quantifier order of Chen's formalization. Otherwise, take counterexamples with density at most $1/j$ and cardinality at least $j$ for one fixed positive error. [Sparse audit at the verified revision](https://github.com/DenisUkranian/erdos-708-research/blob/e6ae8cebb3ce37ce282c2d70109caaeba677706e/research/asymptotic_continuation_2026_12_02/VanishingDensityAudit.md) · [Formal density split](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/Erdos708/Foundations.lean#L1221).

Every counterexample sequence has a subsequence whose densities converge. A positive limit is excluded by the occupancy argument and upward rounding. Limit zero is excluded by the sparse audit. This proves the coefficient-two asymptotic using the cited written arguments and occupancy certificate.

## Verification scope

The independent C++17 replay of Chen's Section 6.2 calculation, with floating-point contraction disabled, reproduced all 2,199,464 explicitly checked boxes and the minimum explicit lower enclosure $1.0043530022236118$. The analytic baseline covers boxes omitted by the checker and yields the claimed global threshold $1+2^{-12}$. The replay verifies the finite numerical calculation. The manuscript gives the arguments linking the boxes to continuous spectra and then to shifted intervals. [Original checker](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/computations/erdos708_half_price_occupancy_certificate.cs) · [Recorded independent replay](../external_asymptotic_2026_12_04/other-work.md).

In Lean, `restrictedArithmeticTransfer_of_intermediate` takes `IntermediateResidueOccupancy` as a hypothesis. The final declaration `weakUpperConjecture_of_sparse_and_intermediate` takes both `SparseUpper` and `IntermediateResidueOccupancy`. The written inputs above supply those two statements for this proof chain. The local finite replay and the conditional Lean theorem have different verification scopes. [Transfer in Lean](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/Erdos708/BudgetComparison.lean#L3723) · [Conditional final theorem](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/Erdos708.lean#L15) · [Formalization audit](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/GAP_REPORT.md).
