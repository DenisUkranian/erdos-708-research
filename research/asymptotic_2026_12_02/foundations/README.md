# Erdős–Surányi problem 708: foundations and finite computations

Write $\tau(A,I)$ for the minimum number of distinct positions in $I$ whose product is a multiple of the product of $A$. The bounds below all use the “at most” convention.

| Source | Bound | Hypotheses or verification |
|---|---|---|
| [Quadratic regime](quadratic/proof.md) | $\tau\le2n-0.001 n^{1/4}$, or $\tau\le2n-0.010n^{1/3}$ when $M\ge4n^2$ | The first bound assumes $M\ge(n-0.0001n^{1/4})^2$. Both hold for sufficiently large $n$, uniformly in the shift. |
| [Shifts](density/shifts.md) and [few components](density/runs.md) | $n+o(n)$, including simultaneous prime-power level demand | Positive density and a shift near a multiple of the source lcm, or positive density and $o(M)$ interval components for any shift. |
| [Sharpness of the shift condition](density/sharp-shift.md) | For any $C>1$ and fixed density strictly between 0 and 1 there are examples with $x+M\le M^C$ and $\tau\ge(1+\epsilon)n$ | Here $\epsilon>0$ depends on $C$ and the density. |
| [Prime support](families/prime-support.md) | $\tau\le(1+o(1))n$ | The whole source involves $o(\log n)$ distinct primes, with unrestricted shift. |
| [Reciprocal-mass certificate](duality/reciprocal-mass.md) | Joint certificate when the sum of reciprocal primes is at most one | Improves the earlier half threshold for the conditional slice. The note gives the full hypotheses and the deduction for integral covers. |
| [Explicit finite bound](finite-bound/proof.md) | $g(n)\le\lfloor119n/20\rfloor+\pi(12n)$ | Every $n$, by modifying Tripodo's proof and verifying a rational certificate on 1,581 cells. The separate asymptotic coefficient three is stronger at leading order. |
| [Nine-source frontier](g9/README.md) | Excludes 26,044,729 candidate group pairs | A normalized obstruction with exactly two primes at least 13 cannot have both above $\sqrt M$. Other cases remain open. |
| [Semiprimes](semiprimes/second-order.md) | $2n-\sqrt{6n}+O(1)$ for the extremum over semiprime sources | Includes squares. The project had previously studied the exact $G_2$ formula. |

For the explicit bound run `python3 finite-bound/verify_708_h595.py`. For the nine-source branch run `python3 g9/replay.py` with a C++17 compiler. A separate script, `duality/check.py`, illustrates the finite combinatorial identities. The unrestricted asymptotic and the exact universal coefficient two remain open.

## Papers and dependencies

- [Quadratic regime, PDF](quadratic/proof.pdf) and [TeX source](quadratic/proof.tex).
- [Density and special families, PDF](density-and-families.pdf) and [TeX source](density-and-families.tex).
- [Necessary condition for a violation of coefficient two](Erdos708_asymptotic_reduction_RU.md). This excludes classes with bounded reciprocal mass of the external support under the stated hypotheses.
- [Dual comparisons and Lean checks](../dual/README.md).
- [1 December dual formulation](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-stage4-joint-threshold-duality.md), [uniform coefficient three](../../uniform_three_2026_11_26/README.md), [Hu's quadratic threshold](https://aixiv.science/abs/aixiv.261127.000002), [Tripodo's explicit finite bound](https://hexagonmath.org/2611.01306v1).
