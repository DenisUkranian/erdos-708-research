# Erdős Problem 708

[Strict bound (PDF)](paper/EP708_Integral_Bound.pdf) · [Square-root law (PDF)](paper/SquareRoot.pdf) · [Lean proofs](lean/) · [Interactive example](https://denisukranian.github.io/erdos-708-research/#example)

Take $n$ distinct integers at least $2$, with largest value $M$. How many entries must we choose from any $M$ consecutive integers so that their product is divisible by the product of the inputs? Write $g(n)$ for the smallest number that always suffices as an upper bound.

For every $n\ge 1$, the [lower bound](lean/src/SquareRootLimit.lean) and [strict upper bound](lean/src/StrictResult.lean) give

$$
2n-\sqrt{6n}+\tfrac12 < g(n) \le 2n-1.
$$

In particular, $g(n)/n\to 2$. The [unrestricted theorem](lean/src/RootConclusion.lean) determines the order of the saving.

$$
\boxed{2n-g(n)=\Theta(\sqrt n)}
$$

For [semiprimes, including squares](lean/src/SPResult.lean), the sharper formula is $g_{\mathrm{sp}}(n)=2n-\sqrt{6n}+O(1)$.

## Why six inputs can require seven entries

Form all six products of two primes from $17,19,23$, allowing squares. Center an interval of $529$ integers at $c=(17\cdot19\cdot23)^2$.

[![A minimum cover at offsets −23, −19, −17, 0, 17, 19 and 23. Select the diagram to try the example.](paper/seven.svg)](https://denisukranian.github.io/erdos-708-research/#example)

We need four copies of each prime. The center supplies two of each. Every other entry supplies at most one factor, since a product of two would divide its distance from the center and $264<17^2$. The six marked neighbors supply exactly what is missing.

[Problem statement](https://www.erdosproblems.com/708) · [Papers and sources](paper/) · [Verification logs](lean/#verification) · [Earlier work and credits](PRIORITY.md)

Denis Paliy · AI-assisted preprints for independent review
