# The one-third threshold and additional cover families

An optimal dual vector can be compared with one supported on prices in [0,1/2] or equal to 1. The loss can come only from target rows with one or two occurrences priced above 1/3. Any counterexample of fixed positive density therefore requires positive reciprocal mass at prices up to 1/3. The unrestricted asymptotic remains open.

| Result | Written proof | Lean verification |
| --- | --- | --- |
| One-third threshold for an optimal vector, with a stable version for concentrated background and nearly optimal prices. | [OptimalThird_RU.md](../OptimalThird_RU.md) | [OptimalThird.lean](../OptimalThird.lean) |
| Further exact rounding costs and a stable example of tied triples at 1/3. | [ComplementaryPath_RU.md](../ComplementaryPath_RU.md) | [OptimalPath.lean](../OptimalPath.lean) |
| Light prices from β to 1/2 and heavy prices from 20(1−β)/(20−17β), with a growing core. | [WideNearUnitCore_RU.md](../WideNearUnitCore_RU.md) | [WideNearUnitCore.lean](../WideNearUnitCore.lean) |
| Separated exterior support bands with arbitrary prices in the upper band. | [SeparatedBands_RU.md](../SeparatedBands_RU.md) | [SeparatedBands.lean](../SeparatedBands.lean) |
| Exact $2n$ cover for $M^{0.33}<p≤M^{0.331}$ and $M^{0.34}≤q≤M^{0.3536}$, with arbitrary cofactors. | [NearCubicPairs_RU.md](../NearCubicPairs_RU.md) | [NearCubicPairs.lean](../NearCubicPairs.lean) |
| Exact covers for separated prime cofactor classes, including simultaneous source row types. | [SeparatedCore_RU.md](../SeparatedCore_RU.md) | [SeparatedCore.lean](../SeparatedCore.lean) |
| Mixed comparison given sufficient mass of compatible inexpensive predecessors. | [HeavyLowering_RU.md](../HeavyLowering_RU.md) | [HeavyLowering.lean](../HeavyLowering.lean) |

Run from the parent directory with Lean 4.30.0:

    lean OptimalThird.lean
    lean WideNearUnitCore.lean
    lean NearCubicPairs.lean

Lean checks the finite algebra, numerical bounds and local inequalities. The written proofs supply the sieve, Mertens estimates and limiting arguments.
