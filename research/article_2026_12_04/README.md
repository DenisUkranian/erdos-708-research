# The coefficient two in Erdős–Surányi covering

[Read the article](erdos708.pdf) · [LaTeX source](erdos708.tex) · [Statement and scope](../../STATUS.md) · [JSP proof references](jsp-000577.md).

The article presents the asymptotic proof as analytic inequalities. Its new dense estimate keeps the exact diagonal term in the second moment. It gives the exact hinge comparison when the reciprocal mean and the floor loss satisfy the stated inequality. A fixed mean above $4/3$ suffices at large length and mean at least $2$ suffices at every length for the small-prime pool.

## Checked statements and attribution

| Source | Result and attribution |
| --- | --- |
| [RawMoments.lean](RawMoments.lean) | Raw-moment calculation with the exact diagonal and exact capped-load comparison. It imports the project's layer counts and Mathlib. |
| [LowerIndependent.lean](LowerIndependent.lean) | Independent Lean proof of the classical Erdős–Surányi lower bound, including the existence of a narrow prime band. It imports only Mathlib. |
| [BinomialSparse.lean](BinomialSparse.lean) | Elementary dyadic prime estimates and sublinear prime counts through $4n$. It imports only Mathlib. |
| [BoxRounding.lean](BoxRounding.lean) and [IndependentUpperBridge.lean](IndependentUpperBridge.lean) | Round the small-prime fractional cover by maximizing a quadratic function on its moment fiber, then restore the peeled rows. This proves the sparse integer estimate from the stated small-prime fractional hypothesis using Mathlib and local modules. |
| [OneSpareScalar.lean](OneSpareScalar.lean) | Complete reserve inequality for one-spare scalar comparison, including every real $0\le s\le\lambda$. It imports only Mathlib. |
| [SubquadraticExact.lean](SubquadraticExact.lean) | Weighted Hall matching and arithmetic estimates for a $2n-1$ cover whenever $M\ge(199/200)n^2$ and $n$ is sufficiently large. The [full proof](subquadratic-exact.md) is written. |
| [QuadraticExact.lean](QuadraticExact.lean) | Multiple-union and reservation lemmas for a cover of size at most $2n-1$ at $M\ge n(n-1)$ for sufficiently large $n$. The [full argument](quadratic-exact.md) is written. |
| [WideIntervalUpper.lean](WideIntervalUpper.lean) | For $M\ge2n^3$, exact $2n$ covers in every positive interval. [Short proof](wide-interval-upper.md). |
| [UpperReduction.lean](UpperReduction.lean) | The full limit from two middle-length comparisons. Both hypotheses are restricted to $2n<M<2n^3$. |
| [FullLimit.lean](FullLimit.lean) | The project's definition of the uniform budget and the limit theorem from a supplied upper asymptotic. This module and its lower proof can build with Mathlib and local definitions alone. |
| [FullAsymptotic.lean](FullAsymptotic.lean) | Proof that the least uniform budget satisfies $g(n)/n\to2$. It joins the independent lower proof with Begcdn's upper theorem at the pinned revision. |

The article and Lean modules document the project’s contributions in a public revision. The unrestricted upper asymptotic and the divisor-polynomial and sparse arguments used for it are due to Begcdn. The independence of the lower proof concerns its Lean implementation of a classical argument. The source revisions separate authorship of those contributions. A prize determination is the committee's. [Prize scope and process](../plain_language_2026_12_04/prize.md).

The [one-spare comparison](one-spare.md) uses the existing arithmetic bounds and a new concavity argument. Lean verifies the full scalar inequality producing the uniform surplus. A [factorial-moment argument](multi-spare.md) compares several light companions at low intensity. Separate exact results include the [cofactor-cycle criterion](cofactor-cycles.md), the [forest coloring of cofactors](unit-coloring.md), and [Lean-verified restoration of rows with large prime factors](../formalization_2026_12_04/IndependentRestoration.lean). See the [short sparse bridge proof](independent-sparse-bridge.md) and [remaining Lean inputs](upper-route-audit.md) for the alternative written upper route.

## Reproduce the Lean checks

Use Lean 4.33.1 and the Mathlib revision of [Begcdn's pinned source](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f). The local checks through `UpperReduction` require only [Mathlib at `0df444a`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and the listed local sources. For the last check, build the pinned upper proof with `lake build`. Run the commands from that checkout after setting `repo` to this project's path.

```sh
repo=/absolute/path/to/erdos-708-research
base="$repo/research/formalization_2026_12_04"
article="$repo/research/article_2026_12_04"
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean -R "$base" -o "$out/CoverBudget.olean" "$base/CoverBudget.lean"
lean -R "$base" -o "$out/PairCoverPipeline.olean" "$base/PairCoverPipeline.lean"
lean -R "$base" -o "$out/IntervalLevelCover.olean" "$base/IntervalLevelCover.lean"
lean -R "$base" -o "$out/IntervalCounts.olean" "$base/IntervalCounts.lean"
lean -R "$base" -o "$out/ExactFiniteLifting.olean" "$base/ExactFiniteLifting.lean"
lean -R "$base" -o "$out/IndependentRestoration.olean" "$base/IndependentRestoration.lean"
lean -R "$article" -o "$out/RawMoments.olean" "$article/RawMoments.lean"
lean -R "$article" -o "$out/LowerIndependent.olean" "$article/LowerIndependent.lean"
lean -R "$article" -o "$out/BinomialSparse.olean" "$article/BinomialSparse.lean"
lean -R "$article" -o "$out/BoxRounding.olean" "$article/BoxRounding.lean"
lean -R "$article" -o "$out/IndependentUpperBridge.olean" "$article/IndependentUpperBridge.lean"
lean -R "$article" -o "$out/OneSpareScalar.olean" "$article/OneSpareScalar.lean"
lean -R "$article" -o "$out/FullLimit.olean" "$article/FullLimit.lean"
lean -R "$article" -o "$out/WideIntervalUpper.olean" "$article/WideIntervalUpper.lean"
lean -R "$article" -o "$out/QuadraticExact.olean" "$article/QuadraticExact.lean"
lean -R "$article" -o "$out/SubquadraticExact.olean" "$article/SubquadraticExact.lean"
lean -R "$article" -o "$out/UpperReduction.olean" "$article/UpperReduction.lean"
lean -R "$article" -o "$out/FullAsymptotic.olean" "$article/FullAsymptotic.lean"
```

The axiom reports for the article theorems give exactly `propext`, `Classical.choice`, and `Quot.sound`. The [elementary prime-counting replacements](sparse-counting.md) were checked in an isolated build of the upstream `PrizeStatement` with its statement unchanged.
