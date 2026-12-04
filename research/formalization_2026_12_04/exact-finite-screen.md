# Exact-budget bounds for five further sizes

Using the project's bound $g(9)\le13$ as input, the following bounds hold in the at-most-cardinality formulation.

| $n$ | Upper bound on $g(n)$ |
| ---: | ---: |
| 10 | 16 |
| 11 | 19 |
| 12 | 22 |
| 13 | 25 |
| 14 | 28 |

In particular, the strong $2n$ bound holds at these five sizes under the stated input. The project proof of [the bound at nine](../g9_12_or_13/README.md) uses earlier finite cases. The new finite screen does not reprove those upstream results.

## Lifting a covering bound by three positions

Suppose the previous size is covered by $B$ positions. Let $A$ have the next size $n$, let $M=\max A$, and let $I$ have length $M$. Work with positive target integers. An interval containing zero has a one-element cover by zero. Reflecting an all-negative interval reduces its divisibility claim to the positive case.

Given one proposed removable row $a\in A$, cover $A\setminus\{a\}$ by at most $B$ positions. If its maximum is smaller than $M$, use any subinterval of $I$ of that length and keep the returned sites in $I$. Write $D$ for the product of the remaining source rows.

Three elementary rules can extend this cover.

- **Large prime factor.** If a prime $p>B$ divides $a$, append a fresh multiple of $a/p$. There are at least $\lfloor M/(a/p)\rfloor\ge p>B$ such sites. This supplies the entire cofactor including all its remaining powers of $p$. Only one additional valuation unit at $p$ may be missing. Append at most one unused multiple of $p$ to supply that unit.
- **Divisor plan.** After $u$ extra sites have been used, a divisor $d\le\lfloor M/(B+u+1)\rfloor$ with $d\ge2$ has at least $B+u+1$ multiples in $I$. Append one unused multiple to supply $d$, then replace the outstanding row factor by its quotient by $d$.
- **Prime-unit finish.** An outstanding factor $v$ with $\Omega(v)\le j$ can be supplied in at most $j$ sites. Process its prime factors with repetitions. If the current selected product already pays an additional unit at the relevant prime, use no new site. Otherwise append an unused site divisible by that prime.

For either use of the last rule, the full target product is divisible by the product of all sources. This follows from the count $\lfloor M/p^e\rfloor$ of multiples of each prime power in $[1,M]$, which any interval of length $M$ meets or exceeds. Therefore if the currently selected product fails to pay an additional unit, an unused site carrying the prime exists. This argument treats repeated factors individually.

The algorithm first tests the large-prime rule. It then searches a divisor plan using at most three slots, with the prime-unit finish allowed at every step. Call a row hard if both tests fail. If a source has any row that is not hard, it can be covered using at most $B+3$ positions.

## Reduction to a small screen of interval lengths

If $M\le B+3$, use the entire target interval. If $M\ge(B+3)^2$, either $M$ has a prime factor above $B$ or all its prime factors are at most
$$
T=\left\lfloor\frac{M}{B+3}\right\rfloor.
$$
Start with these factors as separate groups and merge two groups whenever their product is at most $T$. If at least four groups remain at termination, take two disjoint pairs. Each pair product is at least $T+1$. The product of the factors of $M$ would then satisfy
$$
 M\ge(T+1)^2>\left(\frac{M}{B+3}\right)^2\ge M,
$$
a contradiction. Thus at most three groups remain. Each fits every divisor slot, so the removable row $M$ is easy.

In the remaining finite range, it suffices to check a length $M>B+3$ for which $M$ is itself hard and there are at least $n$ hard rows. Put $L=\{a\in\{2,\ldots,M\}: a\text{ is hard}\}$. The counterexample under consideration must satisfy $A\subseteq L$.

## Highest valuations pay the whole hard set

For each supported prime $p\le B$, calculate its demand from the whole hard set, $D_p=\sum_{a\in L}v_p(a)$. The $m$ sites of highest $p$-valuation in $I$ supply at least
$$
 \sum_{j=1}^{16}\min\left(m,\left\lfloor\frac{M}{p^j}\right\rfloor\right)
$$
units. Indeed, the number of those $m$ sites with $p$-valuation at least $j$ is the minimum of $m$ and the total count of such sites in $I$. Taking only the first sixteen levels still gives a lower bound.

Choose the smallest $m$ in $[0,B+3]$ for which the displayed capacity meets demand. The verifier uses a cost $B+4$ if this search fails, so it cannot falsely accept from an unavailable budget. Take the union over supported primes of their highest-valued sites. Its size is at most the sum of the verified prime costs. This pays the demands of the whole hard set and hence pays those of every candidate $A$.

## What Lean checks

[ExactFiniteScreen.lean](ExactFiniteScreen.lean) computes these finite screens from Mathlib's prime factors and valuations. It tests every length below $(B+3)^2$, using the divisor plan with unit finishes and the highest-valuation count above. The five computation theorems use `decide +kernel`.

[ExactFiniteLifting.lean](ExactFiniteLifting.lean) proves the fresh-divisor, prime-unit, and large-prime extension rules for arbitrary finite target sets under the required divisibility and multiple-count hypotheses. [ExactFiniteCutoff.lean](ExactFiniteCutoff.lean) proves the numerical contradiction for four terminal groups and verifies that a group fitting the final divisor slot fits every slot. The checked theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The coalescing procedure, valuation ordering, and application of the computed screens to the covering problem are proved in this note.

The previously verified finite bound at nine is an explicit antecedent of the five covering bounds. The inductive steps apply in succession with $(B,n)=(13,10),(16,11),(19,12),(22,13),(25,14)$.
