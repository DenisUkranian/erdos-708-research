# Strict bound in Lean

The [entry point](StrictBound.lean) proves a **conditional** theorem for the at-most formulation of Erdős–Surányi problem 708.

```lean
theorem g_lt_two_mul (base : NarrowBaseResidue) (lp : ScaledVertexExistence)
    (gap : CappedGap) (n : Nat) (hn : 0 < n) : g n < 2*n
```

Here `tau` is the least attainable cardinality of a covering subset of the positive interval. The definition of `g` takes the supremum over all admissible sources of size n, with M exactly their maximum, and all nonnegative shifts. The minimum is attained by `tau_attained`. The proof bounds every attainable minimum before forming the supremum, and proves boundedness explicitly. The intermediate `IntervalClaim` permits every M at least the maximum. The [signed-interval bridge](StrictBound.lean) handles reflection and intervals containing zero.

## Three outstanding statements

| Hypothesis | Precise scope |
| --- | --- |
| [NarrowBaseResidue](NarrowBaseResidue.lean) | For distinct sources of size n ≥ 2, prove strict covering when 2n ≤ M ≤ 2400 and M < 2n³, for starts below the source product. The [Hall replay](verify_cofactor_hall.py) is external to Lean. Periodicity handles all remaining shifts. |
| [ScaledVertexExistence](ScaledVertex.lean) | For M ≥ 2401 and each positive divisor T of the target product, produce a scaled primal vertex and dual prices with the displayed value identity, active tight rows, rank and fractional-site conditions. |
| [CappedGap](CappedGap.lean) | For M ≥ 2401 and all allowed prime prices, prove the shifted inequality for the capped valuations. It has no LP or minimal-counterexample hypotheses. The full transfer of sampled sums remains open. |

Writing V for the sum of the separately capped prime contributions, the last inequality is

$$
2\sum_{a=1}^M (V(a)-2D)_+ + \sum_{i\in I} \min(D,(V(i)-D)_+)
\le 2\sum_{i\in I}(V(i)-D)_+ .
$$

The three statements are sufficient for this route. They are explicit proof arguments. An axiom audit does not discharge them.

## Checked connections

* [WideRangeBridge](WideRangeBridge.lean) imports the strict wide theorem and covers M ≥ 2n³ unconditionally. [FinalReduction](FinalReduction.lean) handles M < 2n and singleton sources.
* [MinimalListPower](MinimalListPower.lean) transfers the minimal-failure estimate to lists. [PowerGrowth](PowerGrowth.lean) turns it into integer inequalities. [SourceFactorRows](SourceFactorRows.lean) constructs the rows with exact prime counts, and [SourceExcess](SourceExcess.lean) compares them to the original distinct source.
* [StockBound](StockBound.lean), [PrimeLedger](PrimeLedger.lean) and [RowBound](RowBound.lean) derive the residual tests and Lemma 9 for all rows, including repeated factors and exceptional small cofactors. [RowAccounting](RowAccounting.lean) sums the actual charges. [BasisMass](BasisMass.lean) proves the fractional mass bound from tight and active rows.
* [ExpensivePrime](ExpensivePrime.lean) forces a prime with $p^{2D}<M^{z_p}$ using integer powers. [StockBudget](StockBudget.lean) proves disjoint accounting of the pure and mixed terms with room for the extra term at $4p^k$. [HighSurplus](HighSurplus.lean) and [VertexGap](VertexGap.lean) use these facts to prove the strict surplus given the interval comparison.
* [ClearResiduals](ClearResiduals.lean) and [ScaledVertex](ScaledVertex.lean) clear every per-occurrence residual by one rescaling. [SiteLoss](SiteLoss.lean) proves the shift comparison for the discarded valuation layers. [CappedGap](CappedGap.lean) thereby reduces the full price inequality to capped prices alone.

## Reproduce

Run the scripts from this directory. Each builds project modules in a fresh temporary directory.

* Lean 4.19.0, core only — `sh check-integral.sh`. The [core audit](AuditIntegral.lean) prints the axiom dependencies of 71 declarations, including helper lemmas and conditional statements. See the [core transcript](lean-replay.txt).
* Lean 4.30.0 with Mathlib v4.30.0 — `sh check-strict.sh`. This builds 81 modules, including the strict wide theorem, the earlier prime-power modules and the full reduction. The [final audit](AuditStrict.lean) prints the definitions, theorem signatures and axiom dependencies. See the [audit output](strict-replay.txt). For a local replay with existing dependencies, set `EP708_DEPENDENCIES` to an absolute Lake workspace containing the pinned Mathlib checkout and manifest. The script reuses only external packages. It renames one `List.Sublist` constructor in a temporary copy of `IntegralLedger.lean` for Lean 4.30 compatibility.

The recorded local audits use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The Mathlib build emits some linter warnings in earlier modules. The script checks the final audit with warnings treated as errors.

The [manuscript](EP708_Integral_Bound.pdf) and its original source archive are unchanged.
