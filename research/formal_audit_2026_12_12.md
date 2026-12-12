# Lean audit of the strict upper bound, 12 December 2026

## Current result on the audit branch

The [final theorem](integral_bound_2026_12_12/StrictResult.lean) uses the [at-most definition of g](integral_bound_2026_12_12/StrictBound.lean). A clean local build of 147 project modules with Lean 4.30.0 and Mathlib v4.30.0 verified

```lean
theorem g_lt_two_mul_unconditional (n : Nat) (hn : 0 < n) : g n < 2*n
```

The [audit](integral_bound_2026_12_12/strict-replay.txt) checks each input of the original reduction and the final type. The proof terms for `narrow_base_proved`, `scaled_vertex_existence`, `capped_gap_proved` and the final bound use only `propext`, `Classical.choice` and `Quot.sound`. The [proof guide](integral_bound_2026_12_12/LEAN.md) explains the new certificates and the large-length inequality.

## Square-root extension

The expanded build covers 191 project modules and runs both audits. The [second transcript](integral_bound_2026_12_12/square-root-replay.txt) records the unconditional lower estimate, the restricted two-sided laws, the semiprime second term and the reduction of the open upper bound. The [guide](integral_bound_2026_12_12/SQUARE_ROOT.md) distinguishes each extremum and lists the remaining conditions.

## Historical notes

The dated notes below describe intermediate stages. Their lists of outstanding hypotheses and CI results apply only to the versions discussed there.

## Unconditional theorem for the wide range

`research/article_2026_12_04/WideIntervalUpper.lean` now contains:

```lean
theorem cover_wide_interval_strict {A : Finset ℕ} {s M : ℕ}
    (hAM : A ⊆ Ioc 0 M) (hn : 0 < A.card)
    (wide : 2*A.card^3 ≤ M) :
    ∃ C ⊆ Ioc s (s+M), C.card < 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ c ∈ C, c
```

The construction reserves one full source element at one target position, allocates the first blocks of all other source rows at distinct positions avoiding it, then allocates the feasible second blocks. One prime-power block per remaining row may be repaired by the layer-cover lemma. The construction uses fewer than `2*A.card` positions even when source rows share prime factors.

**Kernel check:** [GitHub Actions run 48903823304](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48903823304), Lean 4.30.0 / Mathlib v4.30.0. `#print axioms` returns `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.

## List/Finset bridge and reduced global obligation

`research/integral_bound_2026_12_12/WideRangeBridge.lean` proves:

```lean
theorem wide_range_proved : WideRange

theorem reduction_narrow_only
    (base : NarrowBase) (build : NarrowBuild) :
    IntervalClaim
```

**Kernel check:** [GitHub Actions run 48904535892](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48904535892), Lean 4.30.0 / Mathlib v4.30.0. Both depend only on the standard Lean axioms listed above. The version-bridge CI adapts one renamed `List.Sublist` constructor in an intermediate temporary copy of `IntegralLedger.lean`; its original 4.19.0 version remains untouched.

This yields the *exact* remaining ranges:

- `NarrowBase`: strict covering for `M ≤ 2400` where `2n ≤ M < 2n³`, all shifts.
- `NarrowBuild`: construction of the analytic/LP certificate under a minimal failure for `n ≥ 11` and `2401 ≤ M < 2n³`, all shifts.

The original `BaseRange` and `Build` are **not yet established**.

## Lean-core companion lemmas

The separate [Lean 4.19.0 CI](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48904780685) compiles these `research/integral_bound_2026_12_12/` modules:

1. `IntegerAllocation.lean`: nonnegative integer quota allocation.
2. `Lemma9_RowBudget.lean`: conditional arithmetic cases of residual row charges.
3. `BaseRangePeriod.lean`: shift periodicity and the residue reduction.
4. `ObligationEquivalence.lean`: original logical equivalence.
5. `NarrowReduction.lean`: conditional split into wide, finite and narrow Build.
6. `NarrowBaseResidue.lean`: finite shift-period analogue for NarrowBase.
7. `FiniteHallPruning.lean`: numerical soundness of Hall branch pruning.
8. `MatrixAllocation.lean`: simultaneous per-prime integer allocations, allowing repeated row and label occurrences.

These are *genuine checked lemmas*, but some are conditional. They do not provide the missing finite Hall certificate or the required `Inputs` construction for arbitrary minimal counterexamples.

## Reproducibility

The experimental branch `formal-audit-2026-12-12` includes workflows:

- `.github/workflows/lean-formal-audit.yml` for the Lean 4.19.0 core.
- `.github/workflows/wide-strict-audit.yml` for the Mathlib 4.30.0 strict theorem and bridge.

They replay compilation and inspect the declared axioms. The `main` branch is not changed by this audit.

## Unproved obligations

A complete EP708 proof would still require a verified translation of the external bounded-length Hall certificates (`verify_cofactor_hall.py`) into Lean and a proof of `NarrowBuild`: primal-dual LP data, rational scaling, sampling transfer across all shifts, the exceptional prime witness, and conservation plus universal row allocation. No result in this branch declares the general theorem unconditional.


## Follow-up audit: exact checked source and new formal obligations

The comment preceding `cover_wide_interval_strict` was stale. CI run
[48903823304](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48903823304)
used the source at commit
`926dd7da297feeb7a5825c417e477a1e81342921`.
The theorem appears in that exact file, which had Git blob SHA
`966c54371a241e4f43e5a5be7d9a6b1cd3b0b7c8`; the run prints its
axioms as `[propext, Classical.choice, Quot.sound]`. The outdated comment
is now replaced by the source and run identification. The Mathlib CI
workflow now checks both `git rev-parse HEAD = GITHUB_SHA` and byte-for-byte
source equality via `git show HEAD:path | cmp - compiled-file`, and
requires the theorem's axiom audit to appear in the log.

New Lean 4.19.0 module `MinimalFailure.lean` constructs a minimal failing
divisor by strong induction. Kernel replay:
[48905744646](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48905744646).

New Mathlib 4.30.0 module `FiniteCofactorHall.lean` proves the abstract
two-anchor Hall placement theorem `match_from_fiber_counts`; request
budgets follow from actual label fiber counts, with no assumption of
distinct cofactor labels. Another module, `FiniteHallUnion.lean`,
proves `union_lower_bound_step`, the pairwise-overlap lower bound used
by the finite Hall verifier. They and the new `PrimeTopUp.lean` module were all accepted by the
kernel in the *successful* combined Mathlib CI run
[48906452722](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48906452722).
Its axiom audit reports only `[propext, Classical.choice, Quot.sound]`.
`PrimeTopUp.lean` formalizes the uniform-in-shift implication
`forced multiples of p*d → floor(M/(p*d)) < E_p`, given the selected
sites have total p-valuation exactly `E_p - 1`. The antecedent
(factor-replacement forcing all multiples into the chosen cover)
is not yet constructed from minimal failure, so this is conditional
arithmetic, not a global proof.

Importantly, neither the complete numerical Hall certificates for
`NarrowBase`, nor the general LP/analytic certificates for `NarrowBuild`,
has yet been formalized. The unrestricted bound remains **open in this
development**.


## 12 December continuation: minimal-divisor arithmetic (kernel checked)

The previous note's statement that the factor-replacement antecedent was
unproved is now superseded by the following actual Lean proofs.

**Green Mathlib 4.30 CI:**
[48907894934](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48907894934),
[48908456298](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48908456298),
[48908672068](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48908672068),
[48909613222](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48909613222),
[48910012025](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48910012025).

* `ForcedReplacement.lean`: a fresh multiple of `p*allocated(b)`
  outside the selected cover would replace one site and cover D, contradicting
  failure; therefore every such multiple must already be selected. Works
  even when `p | allocated(b)`.
* `SelectedValuation.lean` and `DivisorDeficit.lean`:
  `D=p*T`, `T | product B`, `D ∤ product B`
  imply the *exact* p-valuation deficit of one, without an allocation
  premise in the latter theorem.
* `MinAllocatedFactor.lean`: the smallest assigned factor d in a
  selected m-site cover satisfies `d^m ≤ product(allocated)`.
* `FactorAllocation.lean`: **unconditional integer divisor
  allocation**: `T>0`, `T | product B` imply a function of strictly
  positive local factors `allocated(b) | b` and
  `product(allocated)=T`; the construction uses gcd cancellation.
* `MinimalCoverSize.lean`, `FullIntervalCapacity.lean`, and the
  `full_supply_finset` theorem in `WideRangeBridge.lean` prove
  that a D/p-cover with `≤m` sites must use exactly m sites if D
  is not coverable within that budget. The target prime capacity follows
  from the original source bounds and arbitrary shifted interval.
* `SmallPrimeFinal.lean` composes these results to obtain `v_p(D)≥2`
  for `p*p≤M`, with no independent assumptions on allocations,
  saturated cover size, or valuation exactness.

The **direct divisor-minimal form** is additionally compiled in
`MinimalPrimeLemma.lean`: if D is a divisor-minimal noncoverable
divisor of the source product, then for every prime `p|D` with
`p*p≤M`, `v_p(D)≥2`, with D/p-cover existence derived by minimality.
Lean printed standard axioms only in
[48910116922](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48910116922).
That overall CI **failed** in a different module,
`QuantitativeFromMinimal.lean`; the error is under correction and
the pass of the stand-alone minimal-prime lemma is still genuine.

The exact **quantitative** inequality
`M^(n-1) < (p*p)^(n-1) * E_p^(2n-1)` already compiles for its
integer allocation/forcing hypotheses in `QuantitativeMultiplicity.lean`.
The stronger `QuantitativeFromMinimal.lean` and
`MinimalPrimePowerBound.lean` aim to derive it directly from
divisor-minimal failure, but should **not** be considered checked until
a new green CI run establishes this.

These results close a significant section of the minimal-divisor
component of `NarrowBuild`. They do **not** construct the rational LP,
sampling transfer, strict surplus, or the full `Inputs` object.
The finite Hall certificates for `NarrowBase` also remain unformalized.


## Further Lean 4.30 results: globally bounded prime exponent charges

**Successful kernel logs, each at the exact GitHub commit shown by Actions:**

* [48910645783](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48910645783):
  `SmallPrimeNumerics.lean` proves the lower bounds
  `E₂ >= 21, E₃ >= 15, E₅ >= 9, E₇ >= 7`
  from the already checked integer exponent-power inequality for
  `M >= 2401` and `n >= 11`.
* [48911464925](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48911464925)
  printed the clean standard-axiom dependency of
  `SmallPrimeNumericsFromMinimal.two_three_five_seven_lower_bounds`
  before encountering an independent `DoublePrimeWindow` error.
* [48911774510](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48911774510):
  the kernel checked `DoublePrimeWindow.double_prime_window_of_minimal_failure`,
  giving `E_p = 2 -> 625*M < 2704*p*p`. That overall CI run
  failed in `PrimePowerDomination`, fixed in a subsequent green run.
* [48912058727](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912058727):
  **green** Mathlib 4.30 run checking `PrimePowerDomination`, notably
  `prime_power_exceeds_interval`: if `E>=3, k>=10`,
  `M^k < (p*p)^k*E^(2*k+1)`, and
  `E^21 <= p^(10*(E-2))`, then `M < p^E`.
  Also verifies the last condition for every `p>=11, E>=3`,
  using a simple inductive inequality, with no logarithms.
* [48912076989](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912076989):
  **green** check of `WeightedPrimeBudget.weighted_sum_le_denominator`.
  Given `p_i^(E_i) >= M`, a common denominator `K` and
  `product_i(p_i^(v_i)) <= M`, the weighted normalized valuation
  satisfies `sum_i v_i*K/E_i <= K`.
  **Repeated prime occurrences are explicitly allowed.**
* [48912139827](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912139827):
  **green** check of `GlobalRowBudget.row_charge_with_repetitions`.
  When each per-occurrence charge respects its weighted share of the
  row's residual budget, the *sum of all charges* respects the total
  budget. This is global, repetition-safe, and assumes no uniqueness.

Newly proposed but not yet reported as fully kernel-checked in this note:
`AutomaticPrimeBudget.lean` (construct the common denominator),
`PrimePowerFromMinimal.lean` (connect `p^E>M` to the divisor-minimal
counterexample, including small primes).
Both are included in experimental branch CI.

**Unresolved:** These weighted row results are structural conditional
lemmas, not yet a proof that every actual row of the LP rounding
construction satisfies their charge hypotheses. The tight LP basis,
the sampled shifted-interval transfer and the numeric finite-range Hall
certificates are not yet certified by Lean. This is not a claim of a
complete proof of Erdős Problem 708.


## 12 December: repetition-safe row Lemma 9, automatic denominators, and power amplification

Additional **kernel-checked**, unconditional *structural* Lean statements:

* [48911464925](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48911464925) checked
  `SmallPrimeNumericsFromMinimal.two_three_five_seven_lower_bounds` without
  `sorryAx`. This is the composition of the exact 2,3,5,7 numerical
  multiplicity estimates with the minimal-divisor theorem. That overall
  run failed in an independent (subsequently repaired) E=2 module.
* [48911774510](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48911774510)
  checked `DoublePrimeWindow.double_prime_window_of_minimal_failure`
  with only standard Lean axioms: `E_p=2 → 625M < 2704p²`.
* [48912058727](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912058727)
  was **green**: `PrimePowerDomination.prime_power_exceeds_interval`
  proves `M<p^E` from `M^k<p^(2k) E^(2k+1)` and the completely
  integer `E^21≤p^(10(E−2))` certificate. The latter certificate
  is automatic for all `p≥11,E≥3`.
* [48912076989](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912076989)
  was **green**: `WeightedPrimeBudget.weighted_sum_le_denominator`
  proves the normalized valuation budget `Σ v_i/E_i ≤ 1` using
  the product bound `b≤M` and `p_i^E_i≥M`, with repeated primes.
* [48912139827](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912139827)
  was **green**: `GlobalRowBudget.row_charge_with_repetitions`
  proves globally that appropriately weighted per-occurrence charges
  sum to no more than the total row budget, with repeated primes.
* [48912350729](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912350729)
  was **green**: `AutomaticPrimeBudget.automatic_weight_budget`
  constructs the common integer denominator `K=∏E_i` on an arbitrary
  list and obtains the normalized budget without a separately assumed
  common denominator.
* [48912758645](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48912758645)
  checked `PowerAmplifiedBudget.amplified_weighted_budget` and
  `half_weighted_budget` without `sorryAx`. Given `b≤H` and
  `p_i^E_i≥H^r`, it proves `Σ v_i/E_i ≤1/r`, including `r=2`
  and repeated prime occurrences. The overall run failed in another
  module (small-prime case split) and is not a green full-suite result.

## Integrated local replay

The local build checks both `PrimePowerFromMinimal.lean` and `SmallExponentWindows.lean`, including the numerical windows for exponents three and four. In the latter, rewriting the powers in `scaled_exponent_rewrite` already closes the goal in Lean 4.30. Removing the redundant trailing tactic fixes the build. These checks and the new reduction are reproducible with `sh research/integral_bound_2026_12_12/check-strict.sh`.

The three inputs that were open at this stage have since been discharged in the final theorem above.
