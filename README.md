# Erdős Problem 708

[Strict bound (PDF)](paper/EP708_Integral_Bound.pdf) · [Square-root law (PDF)](paper/SquareRoot.pdf) · [Lean verification](lean/) · [Interactive example](https://denisukranian.github.io/erdos-708-research/) · [Earlier work](PRIORITY.md)

## How many integers cover a product?

Take $n$ distinct integers at least $2$ and call the largest $M$. In any interval of $M$ consecutive integers, choose as few entries as possible so that their product is divisible by the product of the original numbers. Let $g(n)$ be the largest minimum over all sets and intervals.

**For every $n\ge 1$, the Lean proofs give**

$$
2n-\sqrt{6n}+\tfrac12 < g(n) \le 2n-1.
$$

**The unrestricted second-order result is now proved in Lean.**

$$
\boxed{2n-g(n)=\Theta(\sqrt n)}
$$

[Theorem](lean/src/RootConclusion.lean) · [Proof guide](lean/SQUARE_ROOT.md) · [Types and axioms](lean/audit/square-root-replay.txt)

In particular, $g(n)/n\to 2$. The [limit audit](lean/audit/limit-replay.txt) checks the extremal definition and the least uniform budget for both positive and signed intervals.

## Six inputs can require seven entries

Take the six pairwise products of $17,19,23$, including squares. Center an interval of $529$ integers at $c=(17\cdot19\cdot23)^2$.

[![Seven selected entries at offsets −23, −19, −17, 0, 17, 19 and 23. The center supplies six prime factors and the other six positions supply one each.](paper/seven.svg)](https://denisukranian.github.io/erdos-708-research/#example)

The inputs require four copies of each prime. The center supplies two of each. Every other entry contributes at most one factor, since its nonzero distance from the center is at most $264<17^2$. The seven entries shown attain the minimum for this interval.

## What Lean proves

| Scope | Result | Proof |
| --- | --- | --- |
| All inputs | $g(n)\le 2n-1$ | [Strict bound](lean/src/StrictResult.lean) |
| All inputs | $2n-g(n)=\Theta(\sqrt n)$ | [Unrestricted theorem](lean/src/RootConclusion.lean) |
| All inputs | $g(n)/n\to2$ | [Limit](lean/audit/AuditLimit.lean) |
| Semiprimes, including squares | $g_{\rm sp}(n)=2n-\sqrt{6n}+O(1)$ | [Second term](lean/src/SPResult.lean) |
| Additional restricted classes | $2n-g_P(n)=\Theta(\sqrt n)$ | [Conditions and proofs](lean/SQUARE_ROOT.md) |

## The square-root saving

[Read the 13-page preprint](paper/SquareRoot.pdf) · [TeX source](paper/SquareRoot.tex) · [Check the proof chain](paper/SquareRoot.md) · [Formal proof](lean/SQUARE_ROOT.md#sieve-reduction)

For some absolute integer $C\ge1$, the proof gives $g(n)+\lfloor\sqrt n/C\rfloor\le 2n$ for every $n\ge1$. It uses a count of marked pairs, a uniform sieve in translated intervals and a bound on the number of lists containing each site. The proof gives no specific value such as $C=20\,000\,000$. The preprint includes the elementary sieve and identifies the Lean proofs of both sieve estimates. Independent mathematical review is pending.

[Problem statement](https://www.erdosproblems.com/708) · [Proof history and attribution](PRIORITY.md) · [Research archive](https://github.com/DenisUkranian/erdos-708-research/tree/cfb6bd8a34b9af02a5e75ed0377355175dcb400d/research)

Denis Paliy · AI-assisted preprints · 12 December 2026
