# Lean proofs for Erdős 708

The [definition of $g$](src/StrictBound.lean) takes the minimum number of entries for each input and then the maximum over inputs and intervals. Both extrema are attained for $n\ge1$. The [budget theorem](src/SquareRootLimit.lean) identifies $g(n)$ with the least uniform upper bound. [AuditLimit](audit/AuditLimit.lean) proves that allowing negative integers and zero gives the same budget.

| Result | Lean theorem | Audit output |
| --- | --- | --- |
| $g(n)\le 2n-1$ for every $n\ge 1$ | [g_le_two_mul_sub_one](src/StrictResult.lean) | [Strict bound](audit/strict-replay.txt) |
| $2n-\sqrt{6n}+\tfrac12<g(n)$ and $g(n)/n\to 2$ | [g_sqrt_lower and tendsto_ratio](src/SquareRootLimit.lean) | [Lower bound](audit/square-root-replay.txt) · [Limit](audit/limit-replay.txt) |
| $2n-g(n)=\Theta(\sqrt n)$ | [Root.unrestricted](src/RootConclusion.lean) | [Square-root law](audit/square-root-replay.txt) |
| No single exact size works at $n=10$ | [noExactTen](../paper/checks/Check708.lean) | [Cross-check](../paper/checks/Check708.txt) |

## Verification

From the repository root, run the following command with Git, Python 3.9+ and Lean 4.30.0 with Lake.

```sh
sh paper/checks/check708.sh
```

The [build script](check.sh) uses [Mathlib v4.30.0](https://github.com/leanprover-community/mathlib4/commit/c5ea00351c28e24afc9f0f84379aa41082b1188f). It builds 27 chapters and one [generated Hall table](audit/BaseDemandGenerate.py) in a fresh workspace. Lean verifies the factorizations and totals. The [wrapper](../paper/checks/check708.sh) adds the fourth audit. Each audit compares theorem types and axiom reports with its recorded transcript. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

To reuse external dependencies, set `EP708_DEPENDENCIES` to the absolute path of a matching Lake workspace containing `lake-manifest.json` and `.lake/packages`. The project proofs are always rebuilt. See the [paper checks](../paper/) for independent finite calculations.

## Proof guide

**Strict bound.** [StrictResult](src/StrictResult.lean) combines the [Hall certificates through length 2400](src/BaseBlocks.lean), a [rational vertex](src/LPTable.lean) and a [comparison of weighted sums](src/CapShiftScored.lean). The comparison uses [223 finite blocks](src/ScalarBelow.lean) and a [weighted Chebyshev estimate](src/EntropyWeighted.lean). [AuditStrict](audit/AuditStrict.lean) checks the result for signed intervals as well.

**Square-root law.** The [supplemental proof](../paper/checks/Check708.lean) gives a short way to inspect how the hypotheses are discharged.

1. [RootSieve](src/RootSieve.lean) proves `short_intervals`. [RoughFinal](src/RoughFinal.lean) proves `rough_quotients` and concludes `squareRootLaw`.
2. Their combination `residual_of_sieves` supplies the input to [priceEstimates_of_residual](src/RootBalance.lean). Then [squareRootLaw_of_estimates](src/RootEstimates.lean) gives the unrestricted result.
3. [RootConclusion](src/RootConclusion.lean) gives an integer $C\ge1$ such that $g(n)+\lfloor\sqrt n/C\rfloor\le 2n$ for every $n\ge1$. The proposed value $C=20\,000\,000$ remains unproved.

[SPResult](src/SPResult.lean) proves $g_{\mathrm{sp}}(n)=2n-\sqrt{6n}+O(1)$ for semiprimes, including squares. [SupportCore](src/SupportCore.lean) covers further classes and the core and residual equivalences. [AuditSquareRoot](audit/AuditSquareRoot.lean) checks these together with the general law.

## Earlier versions

The [original source tree](https://github.com/DenisUkranian/erdos-708-research/tree/3e0d96a42397aa97d3c2a8ba8ddae58903ad6fce/lean/src) retains the former module names and 11 auxiliary files outside the audit dependencies. The section headings follow the former module names.

[Strict proof notes](https://github.com/DenisUkranian/erdos-708-research/blob/3e0d96a42397aa97d3c2a8ba8ddae58903ad6fce/lean/STRICT.md) · [Square-root proof notes](https://github.com/DenisUkranian/erdos-708-research/blob/3e0d96a42397aa97d3c2a8ba8ddae58903ad6fce/lean/SQUARE_ROOT.md) · [Revision cited in the paper](https://github.com/DenisUkranian/erdos-708-research/tree/9726e364d0d1a15eb68c1f048c9fec614e08848c) · [Research archive](https://github.com/DenisUkranian/erdos-708-research/tree/cfb6bd8a34b9af02a5e75ed0377355175dcb400d/research)
