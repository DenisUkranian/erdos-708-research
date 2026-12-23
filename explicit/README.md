# An explicit square-root saving for Erdős problem 708

Denis Paliy · Supplement to [JSP-000577, PR #5876](https://github.com/TheJustinSunPrize/awards/pull/5876) · 24 December 2026 (Kyiv)

For every set $A$ of $n\ge 1$ distinct integers at least $2$, put $M=\max A$. For every $s\in\mathbb Z$ there is a subset $B$ of the integers in $(s,s+M]$ such that

$$
\prod_{a\in A}a\ \bigm|\ \prod_{b\in B}b,
\qquad
|B|+\left\lceil\frac{\sqrt n}{17}\right\rceil\le 2n.
$$

Thus the least uniform upper bound $g(n)$ satisfies $g(n)\le 2n-\lceil\sqrt n/17\rceil$. Since the saving is an integer, this is equivalent to $2n-g(n)\ge \sqrt n/17$. For $1\le n\le289$ this gives the strict bound $2n-1$. For $n\ge290$ it gives at least two units of saving, and for $n\ge1157$ at least three.

The [earlier theorem](../lean/src/RootConclusion.lean) establishes the order of the saving with an unspecified constant. This supplement proves the value $1/17$ directly. It uses no eventual exact formula and makes no optimality claim.

## Checking the statement

The following names are relative to `Erdos708.IntegralBound`. Start with the statement about actual sets, which does not require any convention for extrema.

| Lean declaration | What it checks |
| --- | --- |
| [Explicit.all_intervals](Explicit708.lean#L85-L91) | An actual subset of the shifted interval, with the size bound and divisibility in $\mathbb Z$. |
| [Article.signedG](Article708.lean#L11-L20) | Maximum of the minimum sizes. A finite set enforces distinctness on both sides. |
| [Article.signed_least](Article708.lean#L78-L109) and [Article.signedG_eq](Article708.lean#L111-L136) | The minimum and maximum are attained, and the signed budget equals the original positive-interval budget. |
| [Explicit.all_n, all_real and integral](Explicit708.lean#L71-L83) | The ceiling inequality, the real inequality and $n\le289(2n-g(n))^2$. |
| [Explicit.starting_at_290](Explicit708.lean#L93-L99) | $g(n)+2\le2n$ whenever $290\le n$. |

No upper bound on $M$ is assumed. If the interval contains zero, choose zero. Reflection treats a wholly negative interval. The number of selected entries may depend on $A$ and $s$.

## Why 17 works

Write $\delta=2n-g(n)$. The earlier strict theorem gives $\delta\ge1$. Since $\delta$ is integral, failure of the ceiling bound is equivalent to $n>289\delta^2$. This turns the question into a counting problem. The linked Lean proofs give the details of each step.

1. **Choose an extremal instance.** [Reduction17](Reduction17.lean) takes the least failing $n$, then the least $M$ at that size, and reduces the shift modulo the product. We have $n\ge290$ and $M\ge2n-\delta$. For $\delta=1$, [Appendix708](Appendix708.lean) rules out $M\le2400$ using the finite Hall argument. For $\delta\ge2$, combining $n>289\delta^2$ with $M\ge2n-\delta$ gives $M\ge2304$ directly.
2. **Separate the primes of multiplicity one.** [Prices17](Prices17.lean) chooses a divisor $D$ of the input product, minimal under divisibility among those still requiring $g(n)$ entries. The Lean code calls this divisor $T$. The proof allocates $D$ as a product of divisors $b_i\mid i$ for $i\in A$ and obtains scaled prices $0\le z_p\le1$ from the linear program. Retain each $i$ for which no prime occurring just once in $D$ divides $b_i$. Write $a$ for the number retained. [Multiplicity17](Multiplicity17.lean) and [Final17](Final17.lean) give $a\ge n-\pi(2n)$, with the extra terms in the table below when $\delta\le5$.
3. **Count large prime partners.** Put $V(x)=\sum_{p\mid D}\min(1,z_p v_p(x))$ and $F=\sum_{s<x\le s+M}(V(x)-1)_+-\sum_{1\le x\le M}(V(x)-2)_+$ on the positive instance. If $Q$ consists of primes $q\mid D$ above $\sqrt M$ having a partner $p\mid D$ with $pq\le M$ and $z_p+z_q\ge15/8$, then $(7/8-2\eta)|Q|\le2F$ for the cutoff used in the proof. [Sampling17](Sampling17.lean) compares the shifted sample after deleting just the last layer of the largest prime. [Cut17](Cut17.lean) and [Partners17](Partners17.lean) justify the cutoff and apply this comparison.
4. **Bound the remaining count.** The score of $x$ is $\min(1,(V(x)-1)_+)$. [Records17](Records17.lean) counts pairs $(pd,d)$ with $pd\le M$, $p$ prime and the score of $d$ at least a prescribed threshold. [Squarefree17](Squarefree17.lean) and [Proposition17](Proposition17.lean) use an injection and the partner bound to control the retained inputs. [Fees17](Fees17.lean) and [Explicit708](Explicit708.lean) bound the contribution of each allocated divisor and the total excess from the exceptional primes. [Chi17](Chi17.lean) sums the lengths of intervals between successive score levels. [Bridge17](Bridge17.lean) combines the inequalities to bound $a$.

For $\delta\ge6$, [Endgame17](Endgame17.lean) gives $a<167\delta^2$. The elementary [prime count](Prime17.lean#L108-L119) gives $100\pi(2n)\le42n$. Hence $a\ge0.58n>167.62\delta^2$, a contradiction. Here $0.58\cdot289=167.62$.

For $1\le\delta\le5$, let $n_0=289\delta^2+1$. The flag records whether some prime $p\le\sqrt M$ occurs exactly once in $D$. The lower bound is $n_0-\pi(2n_0)$ plus the indicated extra term. It applies for every $n\ge n_0$ because the pair $2n+1,2n+2$ contains at most one prime. The upper bounds come from [Finite17](Finite17.lean) and [Formulas17](Formulas17.lean). In each row the two bounds are incompatible.

| $\delta$ | Flag | $n_0$ | Extra term | Upper bound on $a$ | Lower bound on $a$ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | false | 290 | 15 | 196 | 199 |
| 1 | true | 290 | 23 | 205 | 207 |
| 2 | either | 1157 | 14 | 681 | 827 |
| 3 | either | 2602 | 14 | 1159 | 1924 |
| 4 | either | 4625 | 14 | 1795 | 3493 |
| 5 | either | 7226 | 14 | 2379 | 5545 |

[Final17](Final17.lean) and [Conclusion17](Conclusion17.lean) assemble the contradiction. The theorem [Explicit.shares](Explicit708.lean#L12-L68) supplies the last estimates. The final statements have no unproved numerical or analytic hypotheses.

## Reproduction

Run from the repository root at the supplement commit, using Bash, Git, Python 3.9+ and elan.

```sh
elan toolchain install leanprover/lean4:v4.30.0
JOBS=4 bash explicit/check.sh > audit-17.txt
```

The [script](check.sh) obtains Mathlib v4.30.0 and checks its revision `c5ea00351c28e24afc9f0f84379aa41082b1188f`. For an offline run, set `MATHLIB_ROOT` to a trusted checkout of that revision with dependencies and compiled library cache installed. [The runner](verify.py) checks its dependency manifest, verifies the original source inventory, and builds all project files in an empty output directory. It checks the three original transcripts byte for byte. It then compiles the 40 supplement modules including [Audit708](Audit708.lean), checks 54 axiom reports and runs Lean's `leanchecker` on the 40 modules in groups of four. Progress goes to standard error. Use a smaller value of `JOBS` on machines with less memory.

The audit prints the definitions and targets. It also checks the project dependencies of the bound, including that it uses the divisor estimates and does not invoke the earlier existential saving or the two-band lower construction. All finite checks used by the proof take place in Lean. Python only orchestrates the replay and validates the evidence. This is a local self-check using Lean and Mathlib. Reviewers can inspect the supplied source and rerun all checks without a separate manuscript.

## Attribution and scope

I developed the explicit bound and its Lean formalization with assistance from OpenAI Codex. This supplement builds on my strict bound and earlier square-root work in the [original submission](../lean/). Ali Romman's earlier proof of $g(n)\le2n$ and of the limit, and begcdn's half-sampling argument, are credited in the [earlier record](../PRIORITY.md). I claim no priority for the original factor of two or the limit.

Denis Paliy
