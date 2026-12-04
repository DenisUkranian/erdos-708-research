# 2 December 2026 research release

This release consolidates the December proof reports and certificates for Erdős Problem 708. These are the results of the 2 December release. The [subsequent review of the external Lean proof](../external_asymptotic_2026_12_04/) records the full coefficient-two asymptotic. [Proof status and the remaining step](../../STATUS.md) · [Claim ledger and dependencies](CLAIMS.md) · [Replay instructions](VERIFY.md)

## Read the proofs

| Topic | Start here |
| --- | --- |
| General restriction on an optimal dual vector | [One-third threshold and concentrated background](dual/OptimalThird_RU.md) · [exact rounding paths and tied triples](dual/ComplementaryPath_RU.md) |
| Mixed prices with an arbitrary growing small-prime core | [Light and unit prices](dual/FullMixedCore_RU.md) · [wider high-price band](dual/WideNearUnitCore_RU.md) · [lower endpoint $511/1026$](dual/BelowHalfWide_RU.md) |
| Remaining support and mass regimes | [Reciprocal mass at most one](dual/ReciprocalMass.md) · [mass cutoff $1.263$](dual/MassThreshold_RU.md) · [separated bands](dual/SeparatedBands_RU.md) |
| Exact product covers by source structure | [Large top pair](dual/ColoredProfiles_RU.md) · [near-cubic top pair](dual/NearCubicPairs_RU.md) · [disjoint cofactor profiles and compatible mixtures](dual/SeparatedCore_RU.md) |
| Large $M$, near-center shifts, smooth support, and semiprimes | [Foundations index](foundations/README.md) · [quadratic proof PDF](foundations/quadratic/proof.pdf) · [density and families PDF](foundations/density-and-families.pdf) |
| Exact finite computations | [Explicit finite bound](foundations/finite-bound/proof.md) · [one $g(9)$ branch](foundations/g9/README.md) |
| Full indexing and original release descriptions | [Dual notes index](dual/README.md) · [release provenance](dual/provenance/README.md) |

## Proof and verification scope

The [Lean problem model](dual/Erdos708.lean) formalizes conditional reductions, with the unresolved hypotheses explicit in the theorem signatures. The other Lean files check local inequalities, rational constants, finite grids, and counterexamples. The analytic arguments for prime estimates, sieve transfers, and uniform limiting errors are written in the proof reports.

The new files are indexed in [SHA256SUMS](SHA256SUMS). The [November checkpoint](https://github.com/DenisUkranian/erdos-708-research/tree/ba57dc6cbd75a8bae687a4ba697a2a3554574a5d) preserves the previous published version and its earlier claim history. Companion sources and their role in the remaining asymptotic are identified in the [claim ledger](CLAIMS.md).
