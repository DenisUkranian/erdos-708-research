# Erdős–Surányi Problem 708

**12 December 2026 · Strict bound verified in Lean.** For every $n\ge 1$, the [final theorem](research/integral_bound_2026_12_12/StrictResult.lean) proves $g(n)<2n$, equivalently $g(n)\le 2n-1$, in the at-most formulation. The covering theorem allows any interval of $M\ge\max A$ consecutive integers. The [proof guide](research/integral_bound_2026_12_12/LEAN.md) explains the three proofs and the new large-length argument. A [clean local Lean 4.30 audit](research/integral_bound_2026_12_12/strict-replay.txt) reports only standard axioms. Independent review of the formulation and manuscript is welcome.

**Square-root deficit in Lean.** For every $n\ge1$, $2n-\sqrt{6n}+1/2<g(n)\le 2n-1$. For distinct semiprimes including squares, $g_{\rm sp}(n)=2n-\sqrt{6n}+O(1)$. For $n\ge 2^{128}$ the [distinct-prime estimate](research/integral_bound_2026_12_12/SupportRange.lean) saves at least $\lfloor\sqrt n/256\rfloor$ whenever each number has at most two distinct prime factors, regardless of their exponents. The [square-root proof guide](research/integral_bound_2026_12_12/SQUARE_ROOT.md) lists the other classes with a two-sided law and the [remaining cases](research/integral_bound_2026_12_12/SupportCore.lean) for the unrestricted upper bound. The general claim $2n-g(n)=\Theta(\sqrt n)$ is open in this development.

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
| Strict upper bound | [Lean proof for all lengths and shifts](research/integral_bound_2026_12_12/StrictResult.lean), [definitions](research/integral_bound_2026_12_12/StrictBound.lean) and [replay script](research/integral_bound_2026_12_12/check-strict.sh). |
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
