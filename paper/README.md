# Erdős 708 · Preprints

| Paper | Result for the least uniform budget | Source |
| --- | --- | --- |
| [An integral bound](EP708_Integral_Bound.pdf) | $g(n)\le 2n-1$ for every $n\ge1$ | [TeX](EP708_Integral_Bound.tex) |
| [A square-root deficit](SquareRoot.pdf) | $2n-g(n)=\Theta(\sqrt n)$ for unrestricted inputs | [TeX](SquareRoot.tex) |

The second paper uses the comparison in Section 3 of the first. The saving holds for some absolute constant. Appendix C of the first paper and Section 8 of the second explain how the arguments correspond to the [Lean proofs](../lean/).

Denis Paliy · 12 December 2026 · AI-assisted preprints for independent review

## Reproduce the checks

Run either command from the repository root.

```sh
sh paper/checks/check708.sh
python3 paper/checks/verify.py
```

**Lean 4.30.0.** The [supplemental check](checks/Check708.lean) runs alongside the main audits. It derives the price estimates from both sieve theorems and obtains a common constant for the core and residual bounds. It also proves that requiring one exact selection size fails at $n=10$. [Expected output](checks/Check708.txt) · [Original proof guide](https://github.com/DenisUkranian/erdos-708-research/blob/3e0d96a42397aa97d3c2a8ba8ddae58903ad6fce/paper/SquareRoot.md)

**Python 3.9+** uses only the standard library. The [verifier](checks/verify.py) combines the [original scripts and logs](https://github.com/DenisUkranian/erdos-708-research/tree/3e0d96a42397aa97d3c2a8ba8ddae58903ad6fce/paper/checks) cited in the integral paper. These finite checks are independent of Lean.

- Two calculations of (A.2) check 1,999,992 lengths. The minimum margin is $16/64$, first attained at $N=13$.
- Rational logarithm bounds check the numerical estimates, assuming the cited Rosser–Schoenfeld inequalities.
- The [Hall test](https://github.com/DenisUkranian/erdos-708-research/tree/3e5fc2ac1ea8292b3e6f3b5febb9be28ace84b37/research/exact_2026_12_05) checks 93 blocks covering $2\le M\le2400$ in 2,241,629 search nodes.

To rebuild a PDF, run `pdflatex` twice on its TeX source with Latin Modern and microtype installed.
