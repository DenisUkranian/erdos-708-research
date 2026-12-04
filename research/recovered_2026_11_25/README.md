# Recovered original research archives — 25 November 2026

The eight research packages and their upper-13 replay log are distributed here in an English edition. Five companion README files in the archives and their nested dependencies have been translated or replaced with their English proof notes. Numerical payloads and verifier sources retain their original bytes. The split-file manifest authenticates the current edition. The [original bytes, manifests and restoration script](https://github.com/DenisUkranian/erdos-708-research/blob/520ee3ce44b47c2dc05aceb359ad73c8fed6eaae/research/recovered_2026_11_25/README.md) are available at the pinned historical revision.

## Restore

From the repository root, run:

~~~sh
python3 research/recovered_2026_11_25/restore_archives.py --output recovered_2026_11_25
~~~

The script reconstructs the English-edition ZIP, checks every part and the combined SHA-256, checks the English-edition packages' SHA-256 and ZIP integrity, and extracts the ZIPs and replay log to the output directory. It refuses unsafe archive paths and different existing output files. To additionally extract the contents of each original ZIP, add --unpack. To rerun the original g(9) upper-13 verifier, use --verify-g9 (Python 3 and g++ C++17 required). This is separate from replaying its upstream finite-case dependencies.

## Inventory

- ERDOS708_g9_new_prime_group_lemmas.zip
- ERDOS708_g9_structural_tail_9450.zip
- ERDOS_708_g9_at_most_two_large_primes.zip
- ERDOS_708_g9_bounds_12_to_13_verified.zip
- ERDOS_708_g9_high_high_frontier.zip
- ERDOS_708_g9_new_partial_closures.zip
- ERDOS_708_g9_partial_new_reductions.zip
- erdos708_descent_attempt.zip

The external redlydi repository is not republished. The current asymptotic work and its corrections are indexed in [the November 25 checkpoint](../asymptotic_2026_11_25/README.md). The finite-case results are indexed in [g9_12_or_13](../g9_12_or_13/README.md) and [g9_followup](../g9_followup/README.md).

The original packages are historical research, not independently refereed or uniformly proved results. In particular, the exact g(9) and general asymptotic remain open. The upper-13 computation was actually replayed; the other recovered archives have their original provenance and validation limitations.

## Browseable files

[Source index](SOURCE_INDEX.md): 67 original proof, code, small data and log files, available directly on GitHub in addition to the complete English-edition archives.

## Additional original analytical report

[An Audited Route with Joint Budget Accounting (24 November 2026)](erdos708_route_refinement.pdf) is the original eight-page PDF, restored without modification (SHA-256: 9e91d945af3d394c1e98673acb270ba81bcd43befbda25fdad6653cfd18fd36e). It preserves the same paired optimum while selecting an integer part, the weighted residual factor, a divisor-bank inequality, a quotient descent reduction with endpoint and clipping gains, and finite phase attainment. The required arithmetic descent inequality remains open. This report is a research checkpoint, not a general asymptotic proof.
