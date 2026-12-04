# Erdős–Surányi problem 708, 2 December 2026

| Proof | Result |
| --- | --- |
| [BelowThree_RU.md](../BelowThree_RU.md) | At $n≥ρM$ with fixed $ρ>0$, $τ≤(3−ρ²/400)n+o(n)$ for every shift. |
| [ProductHinge_RU.md](../ProductHinge_RU.md) | Two-threshold comparison for exterior prices zero or in $[16/25,1]$, an arbitrary small-prime core, and unrestricted reciprocal mass. |
| [TieredSpares_RU.md](../TieredSpares_RU.md) | Rowwise dual bound for all prices and localization of a remaining witness. |
| [MixedPairCredit_RU.md](../MixedPairCredit_RU.md) | Joint comparison for heavy and light prices under a bound on the cost of compatible pairs. |

The first theorem and the earlier vanishing-density argument give an absolute improvement over the coefficient three. The unrestricted coefficient two remains open.

## Replay

Lean 4.30.0 checks finite algebra, signs, and rational constants. The written proofs supply the sieve, Mertens' theorem, uniform summation, and subsequence arguments. The assumptions of the final reduction are explicit in `Erdos708.lean`.

```sh
lean Erdos708.lean
lean DensityBudget.lean
lean ProductCorrection.lean
lean ProductBudget.lean
lean ConvexGluing.lean
lean TieredSpares.lean
lean MixedCredit.lean
```

Independent checks using `fractions.Fraction` give the following budget values: P = 19781731/246093750, R(S) = 3773/46080, P(L)/L = 18172381/196875000, R(L)/L = 2334703/23040000 and R(S)/S = 539/4608.
