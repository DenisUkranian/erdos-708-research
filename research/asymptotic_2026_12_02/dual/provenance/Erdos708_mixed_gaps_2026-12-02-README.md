# Mixed prices and cofactor covers

The hinge comparisons give a dual bound of $2n+o(M)$. At positive density, rounding a fractional cover costs $o(n)$. The result for the two largest factors gives an integral cover of size at most $2n$ at every density. The unrestricted asymptotic remains open.

| Result | Written proof | Lean verification |
| --- | --- | --- |
| All light prices up to 1/2 together with unit prices and an arbitrary growing small-prime core. A band near one is available with a positive lower bound on the light prices. | [FullMixedCore_RU.md](../FullMixedCore_RU.md) | [FullMixedCore.lean](../FullMixedCore.lean) |
| Arbitrary light prices up to 1/2 together with unit prices. A band near one is available with a positive lower bound on the light prices. | [UnitMixedBudget_RU.md](../UnitMixedBudget_RU.md) | [UnitMixedBudget.lean](../UnitMixedBudget.lean) |
| Arbitrary growing small-prime core for a mixture with an explicit upper bound on the light prices. | [MixedCoreCap_RU.md](../MixedCoreCap_RU.md) | [MixedCoreCap.lean](../MixedCoreCap.lean) |
| Positive exterior prices at least 511/1026 and an arbitrary small-prime core. | [BelowHalfWide_RU.md](../BelowHalfWide_RU.md) | [BelowHalfWide.lean](../BelowHalfWide.lean) |
| Light prices in [1/3, 1/3+1/75000] and heavy prices at least 5/6. | [MixedThirdFiveSixths_RU.md](../MixedThirdFiveSixths_RU.md) | [MixedThirdFiveSixths.lean](../MixedThirdFiveSixths.lean), [MixedThirdBand.lean](../MixedThirdBand.lean) |
| Exact cover of size at most $2n$ when the two largest prime factors, counted with multiplicity, satisfy $p>M^{1/8}$, $q≥M^{0.48}$ and $pq≥M^{3/4}$ on every source row. | [ColoredProfiles_RU.md](../ColoredProfiles_RU.md) | [ColoredProfiles.lean](../ColoredProfiles.lean) |
| Concentration of the load from an arbitrary group of very small prices. | [ConcentratedPrices_RU.md](../ConcentratedPrices_RU.md) | [ConcentratedPrices.lean](../ConcentratedPrices.lean) |
| Mixed regime with small compatible triple and quadruple moments. | [TripleInteraction_RU.md](../TripleInteraction_RU.md) | [TripleInteraction.lean](../TripleInteraction.lean) |
| Constraints on optimal prices from the directional derivative of the dual objective, and coupled rounding. | [OptimalPath_RU.md](../OptimalPath_RU.md), [CoupledPrices_RU.md](../CoupledPrices_RU.md) | [OptimalPath.lean](../OptimalPath.lean), [CoupledPrices.lean](../CoupledPrices.lean) |

`UnitMixedBudget.lean` reduces the continuous parameter range to 480 rational sign checks in a Bernstein basis. The independent script `unit_bernstein.py` repeats the exact calculation. Lean 4.30.0 covers finite inequalities, constants and local algebra. The written proofs supply the arithmetic comparisons, the linear sieve and the limits.

For the mixed results, run from the parent directory:

    lean UnitMixedBudget.lean
    python unit_bernstein.py
    lean FullMixedCore.lean
    python core_full_certificate.py

Build the local dependency before checking the next file:

    lean -o RootedMixedFull.olean RootedMixedFull.lean
    LEAN_PATH=. lean BelowHalfWide.lean
