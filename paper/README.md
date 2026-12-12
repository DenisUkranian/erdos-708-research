# An integral bound for Erdős Problem 708

[Read the paper](EP708_Integral_Bound.pdf) · [TeX source](EP708_Integral_Bound.tex) · [Lean proof](../lean/STRICT.md)

The [square-root follow-up](SquareRoot.pdf) is a separate proposal for independent review. The [source](SquareRoot.md) records the status at drafting. See the [updated Lean proof map](../lean/SQUARE_ROOT.md#price-estimates) for later checks and the remaining hypothesis.

This is the original research draft dated 12 December 2026. Its preliminary status line predates the [completed Lean proof of the theorem](../lean/src/StrictResult.lean). The formal proof uses a different large-length estimate. The written argument remains available for independent mathematical review.

## Guide for review

The argument uses a minimal divisor D of the source product that would need at least 2n sites. Write L for 2n minus the fractional optimum.

| Part | Claim to check |
| --- | --- |
| Section 1 | Minimality gives a forced multiplicity for every small prime by replacing the smallest allocated factor. |
| Section 2 | An optimal vertex gives L ≤ ∑(1 − z_p), and at least one price exceeds 2 log_M p. All sums in this table are over primes dividing D. |
| Section 3 | The sampling argument leaves two nonnegative sums in (4). Keep the entire current prime and sample individual earlier layers. |
| Section 4 | The first two parts of (7) are strictly bounded in (10). Equation (11) handles coincident witnesses, and the pure and mixed powers used for strictness are disjoint from costs already subtracted. |
| Section 5 | The remaining c_p are split over E_p occurrences. Lemma 9 includes the case of one prime above the square root. Summing over the original, distinct source rows proves L > ∑(1 − z_p). |
| Appendix A | The shifted interval estimate for the sampled layers is uniform in the shift. The finite calculation concerns interval lengths only. |
| Appendix B | The elementary wide-interval argument and the bounded-length Hall computation cover the starting cases. |

## Reproduction

Use Python 3.9 or later with its standard library. Run the following commands in [checks](checks/).

```sh
python3 verify_scalar.py
python3 check_scalar_alternate.py
python3 verify_constants.py
python3 verify_cofactor_hall.py 2400
```

The first two programs check (A.2) for the same 1,999,992 lengths using different computations of T. The first minimum is 16/64 at N = 13. The alternate version updates T when N or its prime cutoff increases. The third program verifies numerical constants using integer powers and rational enclosures of logarithms. It takes the cited Rosser–Schoenfeld inequalities as inputs. The fourth checks the finite Hall inequalities on 93 blocks covering 2 through 2400. The output logs are in the same directory. These checks do not establish the infinite argument on their own.

Use a TeX Live installation with pdfLaTeX, Latin Modern and the packages listed in the source. From the paper directory, run this command twice.

```sh
pdflatex -interaction=nonstopmode -halt-on-error EP708_Integral_Bound.tex
pdflatex -interaction=nonstopmode -halt-on-error EP708_Integral_Bound.tex
```

A newly compiled PDF may differ in metadata.

## Sources

- [Project Hall proof and verifier](https://github.com/DenisUkranian/erdos-708-research/tree/3e5fc2ac1ea8292b3e6f3b5febb9be28ace84b37/research/exact_2026_12_05). The supplied verify_cofactor_hall.py comes from this commit.
- [begcdn's asymptotic argument](https://github.com/begcdn/erdos-708/tree/bb2a4ae9) motivates the fair sampling. No asymptotic error term is used in the exact argument.
- The proof combines the project's earlier fractional comparison and price obstruction with the explicit remainder in Lemma 5 and the simultaneous estimates of Lemmas 7–9. The full argument is reproduced in the manuscript.
