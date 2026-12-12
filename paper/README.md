# Two preprints on Erdős Problem 708

| Result | Paper | TeX | Lean proof guide |
| --- | --- | --- | --- |
| $g(n)\le 2n-1$ for every $n\ge1$ | [An integral bound](EP708_Integral_Bound.pdf) | [Source](EP708_Integral_Bound.tex) | [Strict bound](../lean/STRICT.md) |
| $2n-g(n)=\Theta(\sqrt n)$ without restrictions | [A square-root deficit](SquareRoot.pdf) | [Source](SquareRoot.tex) | [Square-root law](../lean/SQUARE_ROOT.md) |

The two papers use the same least uniform budget. The second uses the comparison in Section 3 of the first. Both conclusions are proved in [Lean](../lean/). The [short proof check](SquareRoot.md) shows how the two sieve results supply the hypotheses of the final argument. The saving constant is existential.

These AI-assisted preprints are available for independent review. The exposition and the formal development differ in a few estimates. Appendix C of the first paper and Section 8 of the second explain the correspondence. See the [attribution record](../PRIORITY.md) for prior work.

To typeset either paper, run `pdflatex` twice on its source with a current TeX Live installation including Latin Modern and microtype.

## Checking the two readings of the problem

The [supplemental check](checks/Check708.lean) proves `noExactTen`. A single exact cardinality for all inputs of size ten would have to be at most eleven on the shortest interval. The existing deficit bound forces a uniform budget of at least thirteen. This formalizes the obstruction on page 1 of the first paper using the general lower bound.

Run `sh paper/checks/check708.sh` from the repository root with Lean and Lake 4.30.0. The wrapper runs the standard build in a temporary copy and adds the [supplemental transcript](checks/Check708.txt), including the proof of the price estimates and the two reductions with the same constant. The ordinary three audits and the 241 proof modules are unchanged.

## Reviewing the integral bound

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
| Appendix C | The Lean theorem, the separate finite checks and the differences between the paper and the formal proof are documented here. |

## Reproduction

Use Python 3.9 or later with its standard library. Run the following commands in [checks](checks/).

```sh
python3 verify_scalar.py
python3 check_scalar_alternate.py
python3 verify_constants.py
python3 verify_cofactor_hall.py 2400
```

The first two programs check (A.2) for the same 1,999,992 lengths using different computations of T. The first minimum is 16/64 at N = 13. The alternate version updates T when N or its prime cutoff increases. The third program verifies numerical constants using integer powers and rational enclosures of logarithms. It takes the cited Rosser–Schoenfeld inequalities as inputs. The fourth checks the finite Hall inequalities on 93 blocks covering 2 through 2400. The output logs are in the same directory. These checks do not establish the infinite argument on their own.

Use a TeX Live installation with pdfLaTeX, Latin Modern and the packages listed in the source. From the paper directory, run the following commands.

```sh
pdflatex -interaction=nonstopmode -halt-on-error EP708_Integral_Bound.tex
pdflatex -interaction=nonstopmode -halt-on-error EP708_Integral_Bound.tex
```

A newly compiled PDF may differ in metadata.

## Sources

- [Project Hall proof and verifier](https://github.com/DenisUkranian/erdos-708-research/tree/3e5fc2ac1ea8292b3e6f3b5febb9be28ace84b37/research/exact_2026_12_05). The supplied verify_cofactor_hall.py comes from this commit.
- [begcdn's asymptotic argument](https://github.com/begcdn/erdos-708/tree/bb2a4ae9) motivates the fair sampling. No asymptotic error term is used in the exact argument.
- The proof combines the project's earlier fractional comparison and price obstruction with the explicit remainder in Lemma 5 and the simultaneous estimates of Lemmas 7–9. The full argument is reproduced in the manuscript.
