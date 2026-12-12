# Verifying Erdős 708

[Strict proof guide](STRICT.md) · [Square-root proof guide](SQUARE_ROOT.md) · [Workflow runs](https://github.com/DenisUkranian/erdos-708-research/actions/workflows/lean.yml)

## Reproduce the check

With Git, elan and a POSIX shell, run this from the repository root.

```sh
elan toolchain install leanprover/lean4:v4.30.0
sh lean/check.sh
```

The [script](check.sh) creates a temporary workspace, checks the Mathlib v4.30.0 revision [c5ea0035](https://github.com/leanprover-community/mathlib4/commit/c5ea00351c28e24afc9f0f84379aa41082b1188f), builds all 227 project modules from source, then checks three audit files with warnings treated as errors. It compares the complete outputs with the checked-in transcripts. The allowed dependencies of the final theorems are `propext`, `Classical.choice` and `Quot.sound`.

| Question | Proof | Statement check | Transcript |
| --- | --- | --- | --- |
| Is the bound strict for all positive sizes? | [StrictResult](src/StrictResult.lean) | [AuditStrict](audit/AuditStrict.lean) | [Strict](audit/strict-replay.txt) |
| Does the unrestricted ratio tend to two? | [SquareRootLimit](src/SquareRootLimit.lean) | [AuditLimit](audit/AuditLimit.lean) | [Limit](audit/limit-replay.txt) |
| Which second-order estimates hold? | [SupportLaw](src/SupportLaw.lean) · [SupportCore](src/SupportCore.lean) | [AuditSquareRoot](audit/AuditSquareRoot.lean) | [Square root](audit/square-root-replay.txt) |

## The same limit in three formulations

The [definitions](src/StrictBound.lean) minimize the number of selected entries, then maximize over all eligible sets and shifts. Both extrema are attained when $n>0$. The [budget formulation](src/CoverBudget.lean) asks for the least $k$ that works for every such input, with **at most** $k$ selected entries. [ExactBudget](src/ExactBudget.lean) proves these definitions agree.

Allowing all integer intervals gives the same least budget for every positive $n$. Reflect negative intervals and take the singleton zero whenever possible. Conversely, the signed budget applies to every positive interval. The theorem `g_signed_isLeast` checks both directions.

The limit audit checks all three formulations in the namespace `Erdos708.IntegralBound`.

```lean
theorem tendsto_ratio :
    Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (nhds 2)

theorem tendsto_min_positive_budget_ratio :
    Tendsto (fun n : ℕ => ((sInf {k : ℕ | PositiveSuffices n k} : ℕ) : ℝ) / n)
      atTop (nhds 2)

theorem tendsto_signed_budget_ratio :
    Tendsto (fun n : ℕ => ((sInf {k : ℕ | SignedSuffices n k} : ℕ) : ℝ) / n)
      atTop (nhds 2)
```

For every $\varepsilon>0$, the theorem `ratio_error` gives $0<2-g(n)/n<\varepsilon$ as soon as $\varepsilon^2n\ge6$. None of the three limits takes a density, factor-count or interval-growth hypothesis. The [reduction of the square-root question](src/SupportCore.lean) proves an equivalence and leaves the unrestricted upper estimate open.

## Reproduction notes

- To reuse a local Mathlib checkout, set `EP708_DEPENDENCIES` to an absolute path containing its Lake manifest and external package directory. Project objects are always rebuilt.
- The [original research tree](https://github.com/DenisUkranian/erdos-708-research/tree/cfb6bd8a34b9af02a5e75ed0377355175dcb400d) includes earlier partial proofs and the Lean 4.19 core audit. The current source uses the Lean 4.30 constructor spelling in `IntegralLedger.lean` directly.
- The [paper checks](../paper/checks/) and optional [table generators](audit/) are independent of proof checking. Lean checks the generated data. The paper uses explicit prime estimates for large lengths where the formal proof uses a weighted Chebyshev estimate.
