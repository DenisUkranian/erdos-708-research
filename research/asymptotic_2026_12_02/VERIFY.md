# Reproduce the December checks

The replay needs Python 3, Lean 4.30.0, and a C++17 compiler for the nine-source certificate. From this directory:

    python3 verify.py
    sha256sum -c SHA256SUMS

To replay only one group:

    python3 verify.py lean
    python3 verify.py certificates

Python uses the standard library. The Lean toolchain is specified in [dual/lean-toolchain](dual/lean-toolchain). With Elan, the runner selects it by starting Lean inside the dual directory. Set the environment variable LEAN to an explicit executable if needed. The runner builds the one imported Lean module in a temporary directory.

## What the replay covers

- **46 Lean sources.** This includes the conditional asymptotic reduction, the one-third rounding inequalities, mixed-price constants, and exact Bernstein and other rational certificates. The final reduction in [Erdos708.lean](dual/Erdos708.lean) has explicit hypotheses for the dense comparison, sparse input, rounding, and prime counts. The finite base cases in [BipartiteCompression.lean](dual/BipartiteCompression.lean) use Lean’s `native_decide`.
- **9 dual Python programs.** These independently replay selected rational grids, Möbius truncations and finite inequalities from the dual reports.
- **3 foundation checks.** The reciprocal-mass finite checks, the 1,581-cell all-$n$ certificate, and the nine-source branch replay. The last compiles a C++17 verifier and checks 15,633,604 nine-carrier pairs and 10,411,125 eight-carrier pairs with zero residual cases in the specified branch.

The arithmetic and analytic inputs to this historical reduction are supplied in the reports. This replay leaves those inputs as Lean hypotheses. The separately [verified external proof](../external_asymptotic_2026_12_04/) establishes the upper asymptotic. The $g(7)$, $g(8)$, and upper-13 $g(9)$ programs are in the [finite-claim packages](../../STATUS.md#finite-claims).

The [repository manifest](../../MANIFEST_SHA256.txt) covers the current English edition. The [2 December checksums](https://github.com/DenisUkranian/erdos-708-research/blob/520ee3ce44b47c2dc05aceb359ad73c8fed6eaae/research/asymptotic_2026_12_02/SHA256SUMS) identify the original release. [Claim ledger](CLAIMS.md) · [Release index](README.md).
