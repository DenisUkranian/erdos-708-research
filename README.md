# Erdős–Surányi Problem 708

**12 December 2026 · Candidate proof of the exact bound.** The new draft proposes $g(n)\le 2n-1$ for every $n\ge 1$ in the at-most formulation. It covers all shifts and all lengths $M\ge\max A$. The finite checks have been replayed. The general argument awaits independent review. The [Lean verification](research/integral_bound_2026_12_12/LEAN.md) now reaches a [conditional theorem for g(n)](research/integral_bound_2026_12_12/StrictBound.lean). Three inputs remain open — the finite base, the scaled LP vertex and a shifted comparison for capped valuations.

[Read the manuscript](research/integral_bound_2026_12_12/EP708_Integral_Bound.pdf) · [LaTeX](research/integral_bound_2026_12_12/EP708_Integral_Bound.tex) · [Source archive](research/integral_bound_2026_12_12/EP708_Integral_Bound_Source.zip) · [Proof guide and reproducibility checks](research/integral_bound_2026_12_12/)

**Asymptotic.** $g(n)=(2+o(1))n$ follows from the Lean-verified upper bound by **@begcdn**, with OpenAI Codex assistance, and the classical Erdős–Surányi lower bound. The corrected catalogue submission was pending when checked on 4 December 2026.

**Earlier exact results.** The [strict covering results](research/exact_2026_12_05/) establish $g(n)<2n$ for every $1\le n\le100$, for arbitrary interval length and shift, and whenever $M\le2n$ for any $n$. The [density comparison](research/strict_support_2026_12_05/) gives $2n-2$ whenever $n/M\ge0.1473$ and $M$ is sufficiently large. The same research notes give exact covers under explicit restrictions on the source prime factors.

[Project site](https://denisukranian.github.io/erdos-708-research/) · [Short article](research/article_2026_12_04/) · [Proof in plain language](research/plain_language_2026_12_04/) · [Proof status](STATUS.md) · [Lean and replay](research/formalization_2026_12_04/) · [Research index](research/) · [Problem record](https://www.erdosproblems.com/708)

## Problem

Take $n$ distinct integers $A\subseteq\{2,3,\ldots\}$, let $M=\max A$, and take an interval $I$ of $M$ consecutive positive integers. Write $\tau(A,I)$ for the least size of $B\subseteq I$ such that

$$
\prod_{a\in A}a\mid\prod_{b\in B}b.
$$

Then $g(n)=\sup_{A,I}\tau(A,I)$. The formalization also handles signed intervals by reflection and the case where $I$ contains zero.

## Review the proofs

| Claim | Evidence |
| --- | --- |
| Unrestricted asymptotic | The independently rebuilt [external Lean proof](research/external_asymptotic_2026_12_04/#verification-and-attribution) establishes the upper bound. The lower bound is classical. |
| Separate asymptotic proof chain | The [occupancy route](research/alternative_routes_2026_12_04/occupancy-route.md) combines Chen Zhisui's dense comparison with the project's sparse argument. Its estimates use written and computational proofs. |
| Exact covers | Lean proves $\tau(A,I)<2n$ when $M\ge 2n^3$ or $M<2n$. The earlier verification gives $\tau(A,I)\le2n$ when $M\le2n$, when [$M\ge 2n^3$](research/article_2026_12_04/wide-interval-upper.md), or when the average number of distinct prime factors is at most two. A [written argument](research/alternative_routes_2026_12_04/three-prime-factors.md) also proves the bound for sufficiently large $M$ when each source integer has at most four distinct prime factors. |
| Small sizes | Lean proves $g(1)=1$ and $g(2)=2$. The [finite-case ledger](STATUS.md#finite-claims) records the later bounds and their dependencies. |

The [Lean replay](research/formalization_2026_12_04/#reproduce-the-lean-checks) builds the in-repository modules against the pinned external proof. The [verification table](research/formalization_2026_12_04/#checked-statements) records the scope of each module. The [file manifest](MANIFEST_SHA256.txt) identifies the current materials.

<a id="proved-regimes-and-bounds"></a>
<a id="earlier-results-in-this-repository"></a>
<a id="4-december-results"></a>
<a id="earlier-december-results"></a>
<a id="finite-cases--provenance-matters"></a>
<a id="core-weighted-approach"></a>
<a id="earlier-research-and-reproducibility"></a>
<a id="known-failed-shortcuts"></a>
<a id="editorial-policy"></a>

## Research archive

The [research index](research/) leads to earlier regimes, finite computations, conditional arguments, and counterexamples. The [previous overview](https://github.com/DenisUkranian/erdos-708-research/blob/97b2ca8c1d9f16465b5558f434ad27e50d1a0b59/README.md) preserves the detailed index at the formalization release. See the [contribution guide](AGENTS.md) and [third-party source policy](EXCLUDED_THIRD_PARTY.md).
