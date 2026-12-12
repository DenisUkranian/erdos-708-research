# A square-root deficit for the Erdős–Surányi interval product problem

[Read the preprint](SquareRoot.pdf) · [TeX source](SquareRoot.tex) · [Formal proof guide](../lean/SQUARE_ROOT.md) · [Earlier draft](https://github.com/DenisUkranian/erdos-708-research/blob/9726e364d0d1a15eb68c1f048c9fec614e08848c/paper/SquareRoot.md)

For the least uniform budget over all sets of $n$ distinct integers at least two and all intervals of length $\max A$, the result is

$$
2n-\sqrt{6n}+\tfrac12 < g(n)\le 2n-c\sqrt n\qquad (n\ge1)
$$

for some absolute $c>0$. The proof leaves the constant unspecified. In particular it does not settle the separate target with $C=20\,000\,000$.

## Where each hypothesis is proved

| Preprint | Lean |
| --- | --- |
| Sections 1–2. The lower construction, wide intervals and comparison | [BandCount](../lean/src/BandCount.lean), [WideFinal](../lean/src/WideFinal.lean), [RootGap](../lean/src/RootGap.lean) |
| Section 3. Uniform sieve and short intervals | [SiftMain](../lean/src/SiftMain.lean), [SiftShort](../lean/src/SiftShort.lean) |
| Sections 4–5. Rounding, residual costs and localization | [RootBalance](../lean/src/RootBalance.lean), [RootResidual](../lean/src/RootResidual.lean), [RootWidth](../lean/src/RootWidth.lean), [RootAllowance](../lean/src/RootAllowance.lean) |
| Section 6. Quotients and bounded overlap | [RootLists](../lean/src/RootLists.lean), [RoughFinal](../lean/src/RoughFinal.lean) |
| Sections 7–8. Counting and conclusion | [RootEstimates](../lean/src/RootEstimates.lean), [RootSieve](../lean/src/RootSieve.lean), [RootConclusion](../lean/src/RootConclusion.lean) |

## A direct Lean check

The following check starts from the two sieve theorems. It derives the price estimates and the unrestricted law, then uses [SupportCore](../lean/src/SupportCore.lean) to obtain one common constant for both reductions. It makes no assumption about `CoreInstance`.

To run this check in isolation, copy the block to a separate file. In a disposable checkout of [the proof revision](https://github.com/DenisUkranian/erdos-708-research/tree/9726e364d0d1a15eb68c1f048c9fec614e08848c), insert `lake env lean -DwarningAsError=true /absolute/path/to/Check708.lean` immediately after `lake build "$@"` in [lean/check.sh](../lean/check.sh) and run `sh lean/check.sh` from the repository root. The ordinary build already checks the [unconditional conclusion](../lean/audit/square-root-replay.txt).

~~~lean
import RootConclusion
import SupportCore

/- Standalone cross-check of the proof at 9726e364d0d1a15eb68c1f048c9fec614e08848c. -/
namespace Erdos708.IntegralBound

theorem verifyPrices : Root.PriceEstimates :=
  Root.priceEstimates_of_residual
    (Root.residual_of_sieves Root.short_intervals Root.rough_quotients)

theorem verifyLaw : SquareRootLaw :=
  Root.squareRootLaw_of_estimates verifyPrices

theorem verifyBoth : ∃ K : ℕ, 256 ≤ K ∧ CoreBound K ∧ ResidualBound K := by
  obtain ⟨K,hk,hr⟩ := squareRootLaw_iff_residual.mp verifyLaw
  exact ⟨K,hk,(core_iff_residual K hk).mpr hr,hr⟩

#print axioms verifyPrices
#print axioms verifyLaw
#print axioms verifyBoth

end Erdos708.IntegralBound
~~~

All three supplemental checks report only `propext`, `Classical.choice` and `Quot.sound`. The proof revision uses Lean 4.30.0. The preprint is an AI-assisted exposition for independent review.
