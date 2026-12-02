# An exact obstruction to the guarded-prefix span

There are seven labels in strictly increasing cost order, indexed from 0 to 6. Their costs are $(9,15,16,22,23,24,25)/100$ and their prices are $(10,25,5,30,80,70,85)/100$. The budget and target threshold are one. Put $U(B)=(W(B)-1)_+$ and $L(B)=(W(B)-2)_+$.

The real linear span of the following guarded-prefix atoms contains no polynomial simultaneously below $U$ on every mask and above $L$ on every feasible mask. The coefficients of the linear combination may have either sign. The obstruction persists when arbitrary constant and singleton terms are permitted.

For each root $q$ and nonempty set $D$ of earlier labels, put $R=1-x_q-x(D)$ and let $E$ consist of the labels earlier than the last label of $D$ and outside $D$. Use the atom only if $R\ge0$ and every label of $E$ costs at most $R$. Its value on $B$ is $y_{D\cup\{q\}}H_R(B\cap E)$. The residual lower-emptiness polynomial $H_R$ is one minus the ordered upper-union sieve. Equivalently, start its constant at one and use coefficient $(-1)^{|J|}$ for each nonempty subset $J$ of $E$ whose descending-cost chain has no even prefix $T$ with $x(T)+\min_{i\in T}x_i>R$. This is the same guard and sieve as in the fixed-parity construction.

## Balancing the atoms

Consider the following multisets, in notation where 023 means the mask containing labels 0, 2 and 3.

| Multiset | Masks in the multiset |
| --- | --- |
| Source | 023 twice, 02345, 02346, 56 twice, 0456, 2456, 3456, singletons 0, 2, 3 twice each, the empty mask twice |
| Target | 04, 24, 34, 0234 twice, 05, 25, 35, 0235, 06, 26, 36, 0236, singletons 5 and 6 twice each |

Every source mask is feasible. For each of the 83 guarded-prefix atoms the sum of its values on the source equals the sum on the target, as can be checked by the explicit subset formula for $H_R$. The two sums of the required bounds are $\sum_{\rm source} L =160/100$ and $\sum_{\rm target} U=120/100$. An admissible polynomial in the atom span would therefore have equal sums on the two multisets, a contradiction. The singleton and empty masks give both multisets size 17 and balance every singleton evaluation. They contribute zero to the hinge sums and to every guarded-prefix atom. Dividing by 17 gives a pair of probability laws that also matches the constant and all singleton moments.

The finite equalities are proved in GuardedSpan.lean by kernel reduction and replayed independently by guarded_span_replay.py. The laws match the specified span, and the three-edge polynomial below separates them in the full feasible-moment system.

## An admissible polynomial outside the span

On the same geometry the polynomial
$$
(20 y_4 y_5 + 30 y_4 y_6 + 20 y_5 y_6)/100
$$
satisfies both pointwise hinge inequalities on all 128 masks. Each of the three pairs costs at most one. The two checks above verify the pointwise signs exactly. Thus this obstruction does not refute the finite moment conjecture or the Erdős–Surányi asymptotic. It rules out even arbitrary signed coefficient adjustments inside the fixed guarded-prefix span.
