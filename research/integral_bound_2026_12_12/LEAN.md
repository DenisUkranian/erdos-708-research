# Strict bound in Lean

The [final module](StrictResult.lean) proves the following declarations in `Erdos708.IntegralBound`.

```lean
theorem g_lt_two_mul_unconditional (n : Nat) (hn : 0 < n) : g n < 2*n
theorem g_le_two_mul_sub_one (n : Nat) (hn : 0 < n) : g n ≤ 2*n-1
```

The [definitions](StrictBound.lean) use the at-most convention. For each finite set A of n distinct integers at least 2, put M = max A. The admissible sets B are subsets of an arbitrary interval of M consecutive positive integers whose product is divisible by the product of A. The value `tau` is the minimum of their cardinalities, and `g n` is the supremum of these minima. The theorems `tau_attained` and `g_isGreatest` show that both extrema are attained. The proof bounds every minimum before forming the supremum.

The stronger `strict_cover` allows any M at least max A. The theorem `strict_cover_signed` covers any integer interval, by reflection for negative intervals and a singleton for intervals containing zero.

## The three inputs of the earlier reduction

| Input | Proof | Scope |
| --- | --- | --- |
| [NarrowBaseResidue](NarrowBaseResidue.lean) | [narrow_base_proved](BaseBlocks4.lean) | The new Hall certificates handle every shift for every length from 2 through 2400. |
| [ScaledVertexExistence](ScaledVertex.lean) | [scaled_vertex_existence](LPTable.lean) | Rational optimal vertex, active basis, capped dual prices and clearing denominators. |
| [CappedGap](CappedGap.lean) | [capped_gap_proved](StrictResult.lean) | Shift comparison for every allowed prime-price vector. |

Each entry has a proof with no additional hypotheses. The original `g_lt_two_mul` is still available as a reduction. The [audit](AuditStrict.lean) checks the final types independently and prints transitive axiom dependencies.

## Finite base

[BaseHall](BaseHall.lean) reserves one source and assigns the hard cofactors by Hall's theorem. A full prime-power factor is removed from each hard source. For each order of cofactor labels, give a label the multiples not already available to any earlier label. These sets are disjoint within that order. The [weighted test](BaseHallWeighted.lean) verifies that the weighted sum of private capacities for each label strictly exceeds its demand times the total weight. Summing over any nonempty subset of labels proves the needed extra unit of capacity.

The [packed verifier](BaseHallQuick.lean) uses divisibility counts uniform in the shift. There are 26 ranges and 141 weighted orders in [blocks 1](BaseBlocks1.lean), [2](BaseBlocks2.lean), [3](BaseBlocks3.lean) and [4](BaseBlocks4.lean). Lean checks the factorizations, demand tables and inequalities by kernel reduction. The [table generator](BaseDemandGenerate.py) and the earlier Python Hall replay are outside the trusted proof.

## Linear program

[RationalVertex](RationalVertex.lean) constructs a rational minimizing vertex. [RationalFarkas](RationalFarkas.lean) gives the separation argument by elimination. [VertexRank](VertexRank.lean) and [VertexLists](VertexLists.lean) supply independent active rows and their list representation. [LPTable](LPTable.lean) connects these results to the actual valuation matrix, clips dual prices at one and uses [RationalScale](RationalScale.lean) to give integral data with a common denominator.

## Shift comparison

The [sampling argument](CapShift.lean), building on @begcdn's work, reduces the price inequality to a [cutoff comparison](CapShiftScalar.lean). The weights at a prime cutoff r are powers of one half with exponent equal to the total multiplicity of primes below r. The [two recurrences](CapShiftRecurrence.lean) compare weighted sums on the initial segment and on shifted intervals. The [proof by induction](CapShiftScoredCore.lean) uses the following three facts.

1. **Small lengths.** [ScalarBelow](ScalarBelow.lean) checks 223 blocks covering every integer from 9 through 100000. The bound uses the total number of prime factors of N! with multiplicity, together with the prime counts at N, ⌊N/2⌋ and ⌊N/3⌋. The [sieve](ScalarLargeMask.lean), [bit counts](ScalarPop.lean) and [grouped quotient sums](ScalarOmegaQuot.lean) are verified. The kernel evaluates the [block predicate](ScalarBlocksCheck.lean). The shorter cases are in [ScalarShort](ScalarShort.lean).
2. **Quotient lengths.** For 1 ≤ t ≤ 300, [score_g](CapShiftGainProof.lean) gives a lower bound of 1 + 2 score(t) on G. The [periodic truncation](CapShiftTrunc.lean) uses divisibility by 2, 4, 8, 3, 9, 5 and 7. The [window certificate](CapShiftWindow.lean) covers all 2520 starts modulo the period and all lengths from 0 through 301. The proof then accounts for 11 and 13 using quotient intervals.
3. **Unbounded range.** [gain_weighted](EntropyWeighted.lean) proves that for N ≥ 100000 the logarithmically weighted score summed over primes in (N/301, N] is nonnegative. [CapShiftWeighted](CapShiftWeighted.lean) transfers this to the credits needed by induction.

### The estimate for large lengths

The Lean proof takes a different route from the explicit prime-counting estimates in Appendix A. Put

$$
\chi(t)=t+\lfloor t/30\rfloor-\lfloor t/2\rfloor-\lfloor t/3\rfloor-\lfloor t/5\rfloor .
$$

This function takes only the values 0 and 1. The [score](CapShiftGain.lean) is a signed sum of 17 terms of the form $a_j\chi(\lfloor t/j\rfloor)/128$. For $m=\lfloor N/j\rfloor$, [EntropyMain](EntropyMain.lean) estimates the logarithm

$$
H(m)=\log\frac{m!\,\lfloor m/30\rfloor!}{\lfloor m/2\rfloor!\,\lfloor m/3\rfloor!\,\lfloor m/5\rfloor!}.
$$

For each index in the list, $|H(m)-(N/j)C|\le 0.00061 N$, where $C=\log(2)/2+\log(3)/3+\log(5)/5-\log(30)/30\ge 0.88$. Expanding the factorials with the von Mangoldt function gives exactly the corresponding sum of $\chi$ over prime powers with logarithmic weights. [EntropyTail](EntropyTail.lean) proves that removing the higher powers and small primes costs at most $1.4N/301+2.6\sqrt{N/j}$ using the [Chebyshev estimates](ScalarChebyshev.lean). The [signed combination](EntropyCombination.lean) uses the lower bound for positive coefficients and the upper bound for negative ones.

This argument needs the scalar criterion only up to 100000. [OneGap](OneGap.lean) records a separate sufficient condition using that criterion at all lengths. The final theorem has no dependency on an assumption that it holds in the infinite range. The optional command `python3 ScalarLargeBlocks.py 100000` reproduces the finite block search.

## Checked connections

* [WideRangeBridge](WideRangeBridge.lean) imports the strict wide theorem and covers M ≥ 2n³ unconditionally. [FinalReduction](FinalReduction.lean) handles M < 2n and singleton sources.
* [MinimalListPower](MinimalListPower.lean) transfers the minimal-failure estimate to lists. [PowerGrowth](PowerGrowth.lean) turns it into integer inequalities. [SourceFactorRows](SourceFactorRows.lean) constructs the rows with exact prime counts, and [SourceExcess](SourceExcess.lean) compares them to the original distinct source.
* [StockBound](StockBound.lean), [PrimeLedger](PrimeLedger.lean) and [RowBound](RowBound.lean) derive the residual tests and Lemma 9 for all rows, including repeated factors and exceptional small cofactors. [RowAccounting](RowAccounting.lean) sums the actual charges. [BasisMass](BasisMass.lean) proves the fractional mass bound from tight and active rows.
* [ExpensivePrime](ExpensivePrime.lean) forces a prime with $p^{2D}<M^{z_p}$ using integer powers. [StockBudget](StockBudget.lean) proves disjoint accounting of the pure and mixed terms with room for the extra term at $4p^k$. [HighSurplus](HighSurplus.lean) and [VertexGap](VertexGap.lean) use these facts to prove the strict surplus given the interval comparison.
* [ClearResiduals](ClearResiduals.lean) and [ScaledVertex](ScaledVertex.lean) clear every per-occurrence residual by one rescaling. [SiteLoss](SiteLoss.lean) proves the shift comparison for the discarded valuation layers. [CappedGap](CappedGap.lean) thereby reduces the full price inequality to capped prices alone.

## Reproduce

Run the scripts from this directory. Each builds project modules in a fresh temporary directory.

* Lean 4.19.0, core only — `sh check-integral.sh`. The [core audit](AuditIntegral.lean) prints the axiom dependencies of 71 declarations, including helper lemmas and conditional statements. See the [core transcript](lean-replay.txt).
* Lean 4.30.0 with Mathlib v4.30.0 — `sh check-strict.sh`. This rebuilds 180 project modules including the [square-root extension](SQUARE_ROOT.md). The [final audit](AuditStrict.lean) prints the definitions, theorem signatures and axiom dependencies. See the [audit output](strict-replay.txt). The separate [square-root audit](AuditSquareRoot.lean) checks the unrestricted lower bound, restricted extrema and the equivalences for the open upper bound. See its [transcript](square-root-replay.txt). For a local replay with existing dependencies, set `EP708_DEPENDENCIES` to an absolute Lake workspace containing the pinned Mathlib checkout and manifest. The script reuses only external packages. It renames one `List.Sublist` constructor in a temporary copy of `IntegralLedger.lean` for Lean 4.30 compatibility.

The recorded local audits use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The Mathlib build emits some linter warnings in earlier modules. The script checks both final audits with warnings treated as errors.

The [manuscript](EP708_Integral_Bound.pdf) and its original source archive are unchanged.
