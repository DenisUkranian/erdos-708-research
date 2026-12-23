# Erdős problem 708 · Explicit bound

This branch adds a quantitative supplement by Denis Paliy to the 12 December proof. For every $n\ge1$ and every integer shift,

$$
g(n) \le 2n - \left\lceil\frac{\sqrt n}{17}\right\rceil.
$$

[Mathematical argument and replay instructions](explicit/README.md) · [Lean theorem](explicit/Explicit708.lean#L71-L99) · [Axiom checks](explicit/Audit708.lean)

Run `bash explicit/check.sh` to rebuild both the earlier proofs and the supplement. The earlier `lean/check.sh` checks the base results alone. The original proof sources and their audit logs are unchanged.

## Original results of 12 December 2026

[Manuscript (PDF)](paper/EP708_Integral_Bound.pdf) · [Lean verification](lean/) · [Interactive example](https://denisukranian.github.io/erdos-708-research/) · [Earlier work](PRIORITY.md)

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

## The earlier square-root saving

[Read the seven-page proof draft](paper/SquareRoot.pdf) · [Source](paper/SquareRoot.md) · [Formal proof](lean/SQUARE_ROOT.md#sieve-reduction)

For some absolute integer $C\ge1$, the proof gives $g(n)+\lfloor\sqrt n/C\rfloor\le 2n$ for every $n\ge1$. It uses a count of marked pairs, a uniform sieve in translated intervals and a bound on the number of lists containing each site. That earlier proof leaves $C$ unspecified. The linked paper is an earlier draft for independent review. The Lean proof uses its own sieve argument.

[Problem statement](https://www.erdosproblems.com/708) · [Proof history and attribution](PRIORITY.md) · [Research archive](https://github.com/DenisUkranian/erdos-708-research/tree/cfb6bd8a34b9af02a5e75ed0377355175dcb400d/research)

Denis Paliy · AI-assisted research draft · 12 December 2026
