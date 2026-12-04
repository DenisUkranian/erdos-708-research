# Dual price comparisons and formal verification

For a positive interval \(I\) the dual objective uses prime prices \(w_p\in[0,1]\), loads \(X_w(v)=\sum_p w_pv_p(v)\) and penalty \(\sum_{b\in I}(X_w(b)-1)_+\). At fixed positive density, rounding a fractional optimum adds \(o(n)\) positions.

The full asymptotic \(g(n)\le(2+o(1))n\) remains open. The table records proved cases and necessary conditions on a possible counterexample.

| Case | Result |
|---|---|
| [Optimal prices up to one third](OptimalThird_RU.md) | Fractional cover \(2n+o(M)\) when \(\sum_{0<w_p\le1/3}w_p^2/p\) vanishes for some optimal vector. A fixed excess gives a positive lower bound for this moment. |
| [Complementary paths in the dual](ComplementaryPath_RU.md) | Exact rounding losses and an arithmetic example of persistent triple ties \(1/3\). |
| [Light and unit prices](FullMixedCore_RU.md) | Comparison for exterior prices in \([0,1/2]\cup\{1\}\) and arbitrary prices on primes up to \(M^{o(1)}\). |
| [A wider band of heavy prices](WideNearUnitCore_RU.md) | Comparison for exterior prices in \([\beta,1/2]\cup[20(1-\beta)/(20-17\beta),1]\) and arbitrary prices on primes up to \(M^{o(1)}\). |
| [Prices below one half](BelowHalfWide_RU.md) | Comparison for nonzero exterior prices at least \(511/1026\), with arbitrary prices on primes up to \(M^{o(1)}\). |
| [Mixed prices near one third](MixedThirdFiveSixths_RU.md) | Comparison for light prices in \([1/3,1/3+1/75000]\) and heavy prices at least \(5/6\) under the stated conditions. |
| [Concentrated background prices](ConcentratedPrices_RU.md) and [large-mass bound](MassThreshold_RU.md) | Concentration of a block of low prices and total weighted reciprocal mass at least \(1.263\). |
| [Separated exterior bands](SeparatedBands_RU.md) | Combining a lower class with arbitrary prices in the upper class under restrictions on admissible products. |
| [Compatible moments](HeavyLowering_RU.md) and [mixed small sets](TripleInteraction_RU.md) | Sufficient conditions using reciprocal masses of compatible mixed products. |
| [Large leading factors](ColoredProfiles_RU.md), [exact profiles](SeparatedCore_RU.md), [near-cubic pairs](NearCubicPairs_RU.md) | Exact integral covers using at most \(2n\) positions in the indicated families, with arbitrary cofactors or the allowed mixtures. |
| [Positive density](BelowThree_RU.md) | For every \(\rho>0\) the assumption \(n\ge\rho M\) gives \((3-\rho^2/400)n+o(n)\). |
| [Unit reciprocal mass](ReciprocalMass.md) and [strict margin](MacroMargin.md) | Sufficient support-mass conditions and a positive allowance above threshold one. |

The adjacent directory contains [mathematical foundations, special families and finite checks](../foundations/README.md). The [original release indexes](provenance/README.md) list intermediate results and commands for reproducing them.

## Additional proofs and intermediate estimates

- [Matching by largest prime](708-largest-factor-hall.md), [saturated pair families](708-saturated-pairs.md) and [bipartite compression](708-bipartite-compression.md).
- [Bohr sets and correlations of dilates](708-katai.md) and [a lower bound at fixed density](708-dense-lower.md).
- [Mixed two-spare defect](MixedSpares.md) and [finite certificate for bounded price deficits](708-deficit-sieve.md).
- [Ordered prices](OrderedWeights_RU.md), [comparison from one half to one for macroscopic primes](708-half-mixed.md), [intermediate result for primes from \(M^{1/7}\)](708-rooted-seven.md), [earlier lower price bound](708-below-half.md) and [earlier mixed result around \(1/3\) and near one](708-mixed-third-near-unit.md). The table lists the subsequent generalizations.
- [Additional note on the explicit finite bound](708-595.md). Its [replay is in the adjacent directory](../foundations/finite-bound/proof.md).

## Scope of the Lean checks

[Erdos708.lean](Erdos708.lean) states the original assertion for arbitrary integer intervals and proves a conditional reduction assuming SparseSequential, DenseHinge, VertexRounding and SublinearPrimeCount. The uniform DenseHinge comparison remains open. The other Lean files check local inequalities, rational computations, finite certificates and counterexamples to stronger intermediate statements. The analytic arguments are given in the written proofs.

The examples require Lean 4.30.0. From this directory run

    lean Erdos708.lean
    lean OptimalThird.lean
    lean WideNearUnitCore.lean
    lean NearCubicPairs.lean
    lean -o RootedMixedFull.olean RootedMixedFull.lean
    LEAN_PATH=. lean BelowHalfWide.lean
    python3 core_full_certificate.py
    python3 separated_bands_certificate.py
