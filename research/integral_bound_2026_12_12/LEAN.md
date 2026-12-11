# Integral bound in Lean 4.19.0

The target in [FinalReduction.lean](FinalReduction.lean) is the positive-interval version of the strict bound. For a duplicate-free list of n distinct integers in [2,M] with n positive, every interval of length M starting at a positive integer must contain a duplicate-free sublist of size strictly below 2n whose product is divisible by the source product.

The general proof remains incomplete. The checked type is

```lean
Erdos708.IntegralBound.reduction (base : BaseRange) (build : Build) : IntervalClaim
```

## Replay

From this directory with Lean 4.19.0 on PATH, run `sh check-integral.sh`. The script uses a temporary directory for all local compiled modules. Only Lean's distribution is needed. The [audit](AuditIntegral.lean) prints the target, its hypotheses and the axioms of all 36 public theorems in this group of files. The [recorded run](lean-replay.txt) used only subsets of `propext`, `Quot.sound` and `Classical.choice`. The count includes helper statements and conditional theorems.

## What is checked

- [IntervalSupply](IntervalSupply.lean) proves full product divisibility for every shift by induction on adjacent interval products. [FinalReduction](FinalReduction.lean) derives the strict bound unconditionally for M < 2n and for singletons.
- [ProductCover](ProductCover.lean) converts the fractional valuation constraints and sitewise factor divisibility into divisibility of the product of the actual rounded support.
- [IntegralLedger](IntegralLedger.lean) computes the rounding cost and the decomposition of each fee. [IntegralBoundStart](IntegralBoundStart.lean) contains the initial pair inequality and row summation.
- [SamplingGap](SamplingGap.lean) sums the pointwise inequality over blocks and any finite sample multiset invariant under complementation.
- [LayerCount](LayerCount.lean) proves the counting and summation arguments for overlapping witness sets. [StrictPower](StrictPower.lean) verifies the arithmetic for the exceptional prime from the scaled hypotheses.
- [Surplus](Surplus.lean) combines these bounds assuming the interval comparison, witness sizes and power data. [FinalReduction](FinalReduction.lean) proves the size and divisibility conclusion from the input data and reduces the target by strong induction on divisors.

## Remaining obligations

1. `BaseRange` requires the strict bound for M ≥ 2n, n ≥ 2 and either n ≤ 10 or M ≤ 2400. The existing Python Hall replay is external evidence. This Lean development has no formal proof of that computation.
2. `Build` requires constructing `Inputs` in the remaining range under a minimal failure assumption. This includes the minimal-divisor estimates, the LP optimum and its tight basis, the passage to a common denominator, the sampled interval comparison and the estimates for actual prime powers, witnesses and row allocations. In particular the `transfer` and `row_bound` fields are hypotheses. The construction is the main unresolved part.

These files accompany the [manuscript](EP708_Integral_Bound.pdf). Its original source archive and checksums remain unchanged.
