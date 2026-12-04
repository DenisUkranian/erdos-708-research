# The asymptotic upper bound for Erdős problem 708

The proof released by **@begcdn** with OpenAI Codex assistance establishes the uniform upper bound $g(n)\le(2+o(1))n$. Combined with the classical lower bound of Erdős and Surányi, this gives $g(n)=(2+o(1))n$. The auxiliary finite certificate that the earlier work in this repository left open is proved by the half-sampling construction in that proof. The statement $g(n)\le2n$ for every $n$ remains a separate problem. [External proof and Lean sources at the verified revision](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f) · [Original problem](https://www.erdosproblems.com/708).

## 1. The uniform comparison that was missing

For a set $A\subseteq\{2,\ldots,M\}$ of $n$ distinct integers and a positive interval $I$ of length $M$, write
$$
 X_w(b)=\sum_{p\le M}w_pv_p(b),\qquad
 \Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+.
$$
The optimum fractional covering cost is $\max_{0\le w\le1}\Phi_A(w)$. Finite linear programming duality gives the hinge from the upper bound of one at each target position. One can cap any price above one at one: decreasing it by $h$ decreases the hinge on each target multiple by exactly $h v_p(b)$. The total available $p$-valuation on $I$ dominates its demand on $A$, by counting multiples of each power of $p$.

The missing positive-density estimate follows from the external theorem `Erdos708.DenseComparison.hinge_bound`. For every $\eta>0$ there is $C_\eta$ depending only on $\eta$ such that for every bounded price vector and every shift,
$$
 \sum_{b=1}^{M}(X_w(b)-2)_+
 \le \sum_{b\in I}(X_w(b)-1)_+ + \eta M+C_\eta. \tag{1}
$$
For any source, $\sum_A X_w\le2n+\sum_{b=1}^M(X_w(b)-2)_+$. Equation (1) therefore gives the dual bound for the whole cube of prices. A primal vertex has at most $\pi(M)$ fractional coordinates: if there are more, the corresponding columns of the valuation matrix are linearly dependent and give a nonzero feasible perturbation in both directions. Rounding those coordinates up yields
$$
 \tau(A,I)\le2n+\eta M+C_\eta+\pi(M).
$$
[Lean statement and proof of (1)](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseComparison.lean).

## 2. The finite certificate that proves the comparison

Order the prime labels by decreasing size. Write $B$ for the set of labels on a row and put $W(B)=\sum_{p\in B}w_p$. A source mask $B$ is feasible when $\prod_{p\in B}p\le M$. The construction takes successive increments of the hinge $(x-d)_+$ with $d\in[0,1]$. It replaces mixed increments by averages over subsets chosen with probability $1/2$ per label. A signed divisor recursion ensures the resulting function is a polynomial supported only on feasible products. Its value on every mask is at most $(W(B)-d)_+$, and on feasible masks it is at least $(W(B)-1-d)_+$. This is the simultaneous polynomial sought in the earlier moment reduction. [Construction and proof](dense-certificate.md) · [Earlier reduction](../asymptotic_continuation_2026_12_02/MomentRoute.md).

The arithmetic transfer requires an error bound that does not grow with the number of masks. For a pool of bounded reciprocal mass, the number of its squarefree products at most $M$ is $o(M)$ uniformly in the pool. To see this, fix a finite initial set of primes with total reciprocal mass greater than the pool bound by a large constant $K$. The primes within that finite set that are absent from the pool have reciprocal mass at least $K$. Every supported product is coprime to their common product. Counting with that fixed modulus gives at most $e^{-K}M+O_K(1)$ such integers, uniformly over the choice of absent primes. The certificate coefficients lie in $[-1/2,1]$. Each supported modulus therefore contributes a bounded discrepancy under translation, even after allowing a fixed periodic background. Weak prices can first be replaced by their mean using a weighted second moment, and truncated small-prime powers supply the periodic background. This yields (1) for the original valuation load. Quantifying the same proof gives a uniform error of order $M/\sqrt{\log\log\log M}$. [Quantitative bound](rate.md). [Thin moduli](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseModuli.lean) · [Periodic background](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DensePeriodic.lean).

## 3. From (1) to the unrestricted asymptotic

If the upper bound failed by a fixed $\delta n$ along a sequence with $n\to\infty$, pass to a subsequence with $n/M\to r\in[0,1]$. For $r>0$, use (1) with $\eta=\delta r/4$. Eventually $\eta M\le\delta n/2$, while $C_\eta+\pi(M)=o(n)$. If $r=0$, use the existing vanishing-density chain or the external sparse proof. Its formal version obtains a fractional cover on the subfamily supported on primes at most $4n$, rounds at a cost of at most $\pi(4n)$, and restores each discarded input with at most two further positions. An interval containing zero is covered by the singleton $\{0\}$. Reflection handles negative intervals. [Vanishing-density chain](../asymptotic_continuation_2026_12_02/VanishingDensityAudit.md) · [Fully formalized assembly](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/AsymptoticCover.lean) · [Quantified final theorem](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/PrizeStatement.lean).

## Verification and attribution

The external theorem uses one uniform integer bound $k\le(2+\varepsilon)n$ for all sources of cardinality $n$ and all intervals of the required length. The hosted replay at the pinned proof revision checked both the modular proof and the exact single-file catalogue submission against the corrected statement. The two hosted axiom audits printed `[propext, Classical.choice, Quot.sound]`. An independent local build of the pinned modular proof also completed successfully on Lean 4.33.1. Its transitive axiom audits for `DenseComparison.hinge_bound`, `AsymptoticCover.integral`, and `PrizeStatement.main` returned the same three axioms. [GitHub Actions log](https://github.com/begcdn/erdos-708/actions/runs/46252785687) · [Statement correction](https://github.com/lefttosolve2/open-math-agents/pull/27059) · [Proof submission](https://github.com/lefttosolve2/open-math-agents/pull/61290).

The independent local check also compiled the exact corrected catalogue declaration, with its namespace, definitions, and type preserved. It imported the compiled modular proof in place of the umbrella Mathlib import and replaced the statement placeholder with `Erdos708.PrizeStatement.main`. Lean reported the same three axioms for `OMA.S_erdos_708.main`. The full standalone submission was checked in the hosted replay.

The upstream environment is pinned to Lean 4.33.1 and Mathlib revision `0df444a`. From a checkout at the pinned proof revision, run `lake exe cache get` and then `./VerifyTarget.sh`. The script checks both the theorem assembled from modules and the catalogue's standalone submission against the corrected type.

The proof submission is dated 29 November 2026. Both catalogue pull requests were open when checked on 4 December 2026. Its existing entry refers to a proof of a different, mis-stated formula. The submitted theorem uses at-most cardinality and the eventual natural-number filter. The catalogue bot reported a failure to build its imported statement. The successful verification above uses the corrected statement at its pinned revision. [Catalogue status](https://lefttosolve.com/p/erdos-708).

An independent finite check uses integer-scaled prices and additive costs. Run `python3 check_half_sample.py` from this directory to reproduce 129,024 checks of the two hinge inequalities, the coefficient range, and zero coefficients outside the feasible support. [Checker](check_half_sample.py) · [Comparison with other public work](other-work.md).
