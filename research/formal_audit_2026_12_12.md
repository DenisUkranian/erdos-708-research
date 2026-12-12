# Lean 708: kernel-checked progress on 12 December 2026

**Research status: partial, not a complete proof of Erdős Problem 708.**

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
