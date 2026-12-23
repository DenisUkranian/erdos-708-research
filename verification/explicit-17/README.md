# Verification of the explicit bound for JSP-000577

**Local self-check passed on 24 December 2026 (Kyiv).** The proof checked is [fc8aa3d0cfa97634e58f08f4551da6297fbfbff0](https://github.com/DenisUkranian/erdos-708-research/commit/fc8aa3d0cfa97634e58f08f4551da6297fbfbff0) on branch `explicit-saving-17`. The source tree used for the run has Git tree ID `ca4bf2c00923403fea35ef0ad43a7bca36c8dc1a`. This record was added afterwards. The original PR continues to identify the separate base proof at `9726e364d0d1a15eb68c1f048c9fec614e08848c`.

[Exact statements and axiom lists](audit.txt) · [Build and kernel replay log](replay.txt) · [Proof guide at the checked revision](https://github.com/DenisUkranian/erdos-708-research/blob/fc8aa3d0cfa97634e58f08f4551da6297fbfbff0/explicit/README.md)

## Scope

[PR #5876](https://github.com/TheJustinSunPrize/awards/pull/5876) takes the least uniform upper bound on the number of selected entries. Let $A$ be a nonempty finite set of distinct integers at least $2$, $n=|A|$ and $M=\max A$. The shift $s$ is any integer. The [direct theorem](https://github.com/DenisUkranian/erdos-708-research/blob/fc8aa3d0cfa97634e58f08f4551da6297fbfbff0/explicit/Explicit708.lean#L85-L91) produces a subset of the integers in $(s,s+M]$. Its product is divisible in $\mathbb Z$ by the product of $A$, and its cardinality plus $\lceil\sqrt n/17\rceil$ is at most $2n$. Both sides are finite sets, so no site can be selected twice. The statement does not require a fixed exact cardinality for every instance.

The formalization uses natural numbers for the positive inputs and integers for the shifted sites. [The extrema](https://github.com/DenisUkranian/erdos-708-research/blob/fc8aa3d0cfa97634e58f08f4551da6297fbfbff0/explicit/Article708.lean#L111-L136) are attained and the signed budget agrees with the original definition for every $n\ge1$.

## Targets and checks

Each of the following declarations has prefix `Erdos708.IntegralBound.Explicit` in [Explicit708.lean](https://github.com/DenisUkranian/erdos-708-research/blob/fc8aa3d0cfa97634e58f08f4551da6297fbfbff0/explicit/Explicit708.lean#L71-L99).

| Declaration | Statement checked |
| --- | --- |
| `all_intervals` | Direct subset and divisibility for every shift |
| `all_n` | $g(n)+\lceil\sqrt n/17\rceil\le2n$ for $n\ge1$ |
| `all_real` | $\sqrt n/17\le 2n-g(n)$ for $n\ge1$ |
| `integral` | $n\le(17(2n-g(n)))^2$ for $n\ge1$ |
| `starting_at_290` | $g(n)+2\le2n$ for $n\ge290$ |

All five report exactly `[propext, Classical.choice, Quot.sound]`. The [audit](https://github.com/DenisUkranian/erdos-708-research/blob/fc8aa3d0cfa97634e58f08f4551da6297fbfbff0/explicit/Audit708.lean) also tests the project dependencies of `all_n` and prints the definitions. Earlier qualitative results are available as imports. The dependency check verifies that this proof reaches `shares` and does not use `Root.uniform_saving`, `Root.uniform_deficit`, `Root.unrestricted`, `band_cost` or `g_sqrt_lower`.

The Linux x86-64 run used Lean 4.30.0 at `d024af099ca4bf2c86f649261ebf59565dc8c622` and Mathlib at `c5ea00351c28e24afc9f0f84379aa41082b1188f`. It reused a local Mathlib cache and compiled the project from source into an empty directory. The 241 original proof modules and three original audit files compiled. The three earlier transcripts matched byte for byte. All 40 supplement modules compiled with warnings treated as errors. All 54 axiom reports passed. Lean's `leanchecker` then replayed the 40 supplement modules. No external prover or independent kernel was used.

## Reproduce

```sh
git clone --single-branch --branch explicit-saving-17 https://github.com/DenisUkranian/erdos-708-research.git
cd erdos-708-research
git checkout --detach fc8aa3d0cfa97634e58f08f4551da6297fbfbff0
elan toolchain install leanprover/lean4:v4.30.0
JOBS=4 bash explicit/check.sh > audit-17.txt
```

To use an existing trusted Mathlib checkout with the corresponding dependencies and cache, set `MATHLIB_ROOT` to its absolute path. The checker validates the dependency manifest. Without that variable the script fetches Mathlib and its cache. This run tested the cached route. The first line of the transcript includes the platform.

This record covers the explicit saving only. It makes no assertion about an optimal coefficient, attribution decisions, priority or award eligibility. The proof and checks were developed with OpenAI Codex assistance. Independent review is requested.
