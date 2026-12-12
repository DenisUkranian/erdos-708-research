# Evidence and attribution

**Literature check · 12 December 2026 · UTC**

[Problem 708](https://www.erdosproblems.com/708) asks for an asymptotic upper bound and a possible factor of two for every size. This project uses the least **upper budget** for the number selected. Requiring exactly the same number in every interval changes the question. The [manuscript](paper/EP708_Integral_Bound.pdf) illustrates the distinction at $n=10$.

## Findings

| Statement | Evidence found |
| --- | --- |
| $g(n)/n\to2$ and $g(n)\le2n$ | Earlier Lean results exist. The earliest successful run located for both is Ali Romman's on 29 November. |
| $g(n)\le2n-1$ for every $n\ge1$ | The earliest explicit manuscript and Lean theorem located in this search are in this project. The dates below document the evidence available for review. |
| $2n-g(n)=\Theta(\sqrt n)$ without restrictions | The [Lean proof](lean/src/RootConclusion.lean) establishes the unrestricted statement. Independent review is pending. No claim of priority is made here. |
| Lower bound and semiprime second term | Earlier constructions and sharper restricted results exist. No claim of numerical priority is made. |

The search compared statements, repositories, commit history and build logs. A commit date alone does not establish when the work first became public. A successful build verifies a particular formal statement. Mathematical priority also depends on earlier versions, public disclosure and independent review.

## The leading term and the factor of two

- **29 November, 01:39 UTC.** Ali Romman's [GitHub Actions log](https://github.com/aliromman/math/actions/runs/46211230895/job/141185176662) records the build of the pointwise and limit modules and replay of 33 modules. At [that revision](https://github.com/aliromman/math/tree/1c1e6c234b34c61797b55ebc1f77de23ee5596e2/conjectures/ErdosSuranyi708), the limit file states $g(n)\le2n$ and $g(n)/n\to2$. [PR 120](https://github.com/aliromman/math/pull/120) also covers positive inputs starting at one. The 1992 strict inequality there has coefficient $2+\varepsilon$.
- **29 November, 04:12 UTC.** The [first commit](https://github.com/begcdn/erdos-708/commit/026f1820a456527a804b2645fc15975417004b9b) of @begcdn's project gives a separate asymptotic upper bound. See the [submitted theorem](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/PrizeStatement.lean) and [independent receipt](https://isitsolved.com/lean/receipts/a120fef1655b). The fair sampling argument in our paper builds on this work. The classical lower construction goes back to [Erdős and Surányi, §9](https://www.renyi.hu/~p_erdos/1959-07.pdf).
- **4 December.** [Zhisui Chen's paper](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex) supplies a separate zero-density argument in §§2–3 and a positive-density argument using occupancy. The [earlier comparison](https://github.com/DenisUkranian/erdos-708-research/blob/cfb6bd8a34b9af02a5e75ed0377355175dcb400d/research/alternative_routes_2026_12_04/occupancy-route.md) documents the alternative route.
- **12 December.** [Manuel Tröger](https://github.com/wtfmanu/erdos-708-asymptotic-solution/tree/e35d4f176eafb1712a850242c0f2e26c1db6e7f3) states an eventual $2n$ bound. [John Tripodo](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/blob/6219cdae3c8231dd1f90c8592f893a3cda472f8e/Erdos708/Unrestricted708.lean) and [Rian-T](https://github.com/Rian-T/erdos-708/blob/d14b226db70f2bdb6c8d6d23ed21eea59cb3c69f/formal/Erdos708.lean) give all-size $2n$ Lean statements. [A separate proposal](https://github.com/mfflanag1/erdos-708/tree/e3a18c0377a6a8036c4a23fe2e5677d24d96bcb8) also targets $2n$.

## The strict improvement

| UTC | Project record |
| --- | --- |
| 11 Dec, 23:03 | [Original manuscript](https://github.com/DenisUkranian/erdos-708-research/commit/81638e6e28d9f582b0fe9b138217dafde10e508b) with the bound $2n-1$. The date in Kyiv was already 12 December. |
| 12 Dec, 13:18 | [Unconditional strict theorem](https://github.com/DenisUkranian/erdos-708-research/blob/c0596d443e92d77bfa39fb80e39b2d6cd505bbec/research/integral_bound_2026_12_12/StrictResult.lean). |
| 12 Dec, 14:14 | [Quantitative lower bound and restricted second terms](https://github.com/DenisUkranian/erdos-708-research/commit/7ce94e44310fac2036e4230aa0a5a6c006d7f4cc). |
| 12 Dec, 14:24 | [Distinct prime-factor estimate](https://github.com/DenisUkranian/erdos-708-research/commit/cfb6bd8a34b9af02a5e75ed0377355175dcb400d) and [verification](https://github.com/DenisUkranian/erdos-708-research/actions/runs/48985193135). |

[Rian-T's introduction](https://github.com/Rian-T/erdos-708/blob/d14b226db70f2bdb6c8d6d23ed21eea59cb3c69f/README.md) links the earlier $2n-1$ draft. A [separate power-saving manuscript](https://github.com/devvv1337/mathematical-results/blob/7f3198748c37fcaeef919938aa8344ac49feb9a2/erdos-708/power-saving/proof.pdf) discusses an eventual improvement of order $n^{1/32}$. This last claim is outside the local Lean proof and would still leave the square-root question open.

## Lower bounds and semiprimes

- **25 November.** [redlydi's report, §5](https://github.com/redlydi/Erdos708-Research/blob/82d29ad6c0d25bc21d067f35058048c18a824ef3/REPORT.md#L57-L62) refers to an earlier exact result on $G_2$. This reference does not by itself document the full formula.
- **2 December.** [The split-band construction](https://isitsolved.com/journal/71cd057a4258) by erdos-sweep with Sanjay Keerthan gives the lower bound. [This project's semiprime note](https://github.com/DenisUkranian/erdos-708-research/blob/3fd612108a19e49823f31b7241fd3f47232213af/research/asymptotic_2026_12_02/foundations/semiprimes/second-order.md) records an independent second-term argument and acknowledges the earlier $G_2$ work.
- **4–5 December.** [Chen's integer bound](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex#L450-L456) is equivalent to $D(D+1)<6n$ for $D=2n-g(n)$. [Corollary 2 of the revised construction](https://isitsolved.com/journal/2612.00762/erdos-708-lower-bound-g-n-2n-sqrt-6n-1-2-with-exactly-solved) gives the $+1/2$ form for $n\ge3$.
- **5–6 December.** [Tripodo's Lean theorem](https://github.com/jjtripodo-lgtm/erdos-708-sharp-blocks/blob/e6617c5b2a56e92c9eaa7274c80cf818f3d6efd0/Solution.lean) bounds a class containing semiprimes. [Chen's §2](https://github.com/zsc907/Erdos_708_strong_conjecture/blob/a5276cd95d59b76d0d16f9f7874d2484eb351e68/erdos-708-results.md#L90-L151) states the exact semiprime conclusion for $n\ge11$.

$$
g_{\rm sp}(n)=2n+1-\left\lceil\frac{\sqrt{24n+1}-1}{2}\right\rceil \qquad (n\ge11).
$$

The exact formula above is from the cited work. Our [local semiprime proof](lean/src/SPResult.lean) proves the second term with a bounded error. Neither statement supplies the unrestricted upper estimate.

## Scope of the search

The search covered the [problem record](https://www.erdosproblems.com/708), [MathWorld](https://mathworld.wolfram.com/Erdos-SuranyiIntervalProductProblem.html), [Is it solved?](https://isitsolved.com/erdos/708), [aiXiv](https://aixiv.online/problems/erdos-708), arXiv, public repository and commit searches, and the linked sources. Search indexes can lag. Private work and unindexed announcements cannot be excluded. The work here was developed with AI assistance, including OpenAI Codex. Corrections with dated sources are welcome.
