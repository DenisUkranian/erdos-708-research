# The Erdős–Surányi problem in Lean 4.30.0

`Erdos708.lean` states the asymptotic conjecture for distinct positive source integers and an arbitrary interval of consecutive integers. For every positive integer `k` and sufficiently large `n`, it asks for a subset of size at most `(2 + 1/k)n`. The formalization proves that enumerating an interval produces no repetitions, gives the exact endpoints, and relates divisibility for signed integer products to divisibility of their absolute values.

The open arithmetic input is `Erdos708.DenseHinge`. It compares the positive part of the load above 2 on `[1,M]` with the positive part above 1 on a translated interval. The error `M/k` is uniform in the shift and in rational prices from `[0,1]`. A rational linear program of this form admits rational optimal prices.

`signed_asymptotic_of_sequential_and_hinge` derives `SignedAsymptotic708` from four hypotheses.

- `SparseSequential` supplies the vanishing-density bound along sequences. Lean derives a common density threshold from this sequential statement. The arithmetic proof uses the earlier [sparse estimates](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-slow-density-and-fixed-gap.md).
- `DenseHinge` is the open uniform comparison.
- `VertexRounding` supplies duality, truncation of prices and rounding at a vertex. The argument for positive intervals appears in [ReciprocalMass.md](../ReciprocalMass.md).
- `SublinearPrimeCount` supplies the prime-counting bound π(M) = o(M).

`DeletionObstruction.lean` checks a finite counterexample to a stronger inequality after deleting the label of greatest cost. The two laws have the same admissible moments. The proposed inequality fails by `231/25715`, while the ordinary hinge comparison holds. Lean also verifies that the two-point moment does not factor.

[MacroMargin.md](../MacroMargin.md) permits a fixed positive increase over reciprocal mass one when the nonzero exterior prices have a fixed positive lower bound. A localized version bounds only the primes compatible with a minimal set, assuming a fixed upper bound on the total exterior mass.

## Replay

Run from the parent directory with the Lean 4.30.0 standard library.

```sh
lean --version
lean Erdos708.lean
lean DeletionObstruction.lean
```

The final `#print axioms` commands list the dependencies. The open comparison is an explicit hypothesis of the conditional theorems.
