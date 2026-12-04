# Exact covers for wide intervals

Let $A\subseteq\{1,\ldots,M\}$ have $n$ elements and let $I$ be any interval of $M$ consecutive positive integers. If $M\ge 2n^3$, then some $B\subseteq I$ has $|B|\le 2n$ and

$$
\prod_{a\in A}a\mid\prod_{b\in B}b.
$$

## Proof

The empty set is immediate. For each $a\in A$, partition its full prime powers between products $d$ and $e$, so that $de=a$. We can ensure $nd\le M$ and either $2ne\le M$ or $e$ is a single full prime power.

If $a<n$, take $d=a$ and $e=1$. If a full prime power of $a$ is at least $n$, take it as $e$. In the remaining case with $n>1$, multiply successive full prime powers until their product $e$ first reaches $n$. Then $n\le e<n^2$, so $nd\le a\le M$ and $2ne<2n^3\le M$. For $n=1$ we can take $d=a$ and $e=1$.

Assign the first blocks $d$ to distinct multiples in $I$. Each block has at least $n$ available multiples. Next assign the blocks $e$ with $2ne\le M$ to further distinct multiples. Each such block has at least $2n$ multiples in $I$. These assignments can be made greedily.

Every unassigned second block is a single prime power. For each prime $p$, let $u_p$ count the unassigned blocks of base $p$, and add the $u_p$ unused positions of highest $p$-valuation, or all unused positions if there are fewer. Fix $j\ge1$. The assigned positions already supply the assigned $p^j$-requirements at distinct positions, because each row uses $p$ in at most one block. The remaining deficit at level $p^j$ is at most $u_p$. The full interval has enough capacity, since it contains at least $\lfloor M/p^j\rfloor$ multiples of $p^j$, and the source has at most that many. The highest-valuation additions therefore cover every deficit. Summing the level counts gives divisibility. Each source row costs one position for its first block and at most one for its second block.

## Role in the asymptotic

Lean checks this exact bound in [WideIntervalUpper.lean](WideIntervalUpper.lean). The proof also covers the case $M=\max A$ in the definition of $g$. At the other endpoint, taking the entire target interval gives a cover of size at most $2n$ when $M\le 2n$, using the same level capacity.

[UpperReduction.lean](UpperReduction.lean) proves the unrestricted limit from the uniform positive-density comparison and the sparse fractional comparison restricted to the small-prime core, both on $2n<M<2n^3$. The theorem uses Mathlib and local modules. The [upper-route audit](upper-route-audit.md) records the analytic inputs still needed for that implication.
