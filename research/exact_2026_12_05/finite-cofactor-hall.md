# Strict integral covers for bounded maxima and bounded cardinalities

**Theorem.** Let $A$ consist of $n\ge2$ distinct integers at least two and let $I$ consist of $M\ge\max A$ consecutive integers. The minimum product-divisibility cover has at most $2n-2$ sites if either $M\le2400$ or $n\le100$. Both ranges include their endpoints. The second statement applies at every interval length. The finite computations below use integer arithmetic and are independent of the previously tabulated individual values of $g(n)$.

## Assigning blocks and finishing prime powers

If the interval contains zero, its singleton suffices. Reflection reduces an entirely negative interval to a positive interval. We henceforth consider a positive interval. For a singleton source, any target multiple of its entry suffices.

A row's full prime powers are the blocks $p^{v_p(a)}$, one per distinct prime. Choose two source rows $a,b$. Each has a target multiple. If these multiples are distinct, reserve them. If they coincide at $x$, reserve $x$ and a second multiple of $h=\gcd(a,b)$. Such a second site exists since $a,b$ are distinct positive multiples of $h$, so $2h\le M$. At every prime-power layer the common site covers the first of any required hits, and the second site covers any layer required by both rows. Thus these two sites cover the two rows at every layer. See the local [two-anchor argument](TwoAnchor.lean).

A row with at most two full prime powers defers both powers (or its only power). For any other row, let $q$ be its largest full prime power and $d=a/q$. One possible treatment assigns $d$ to a previously unused multiple in the target and defers $q$.

After making all block assignments, for each prime $p$ let $u_p$ count its deferred full powers. At every layer $p^j$, the already assigned sites supply the contributions from assigned blocks, since these sites are distinct and each block divides its assigned site. Thus the remaining shortage is at most $u_p$. All of $I$ contains at least $\lfloor M/p^j\rfloor$ multiples, which suffices for the entire source demand at this layer. Add the $u_p$ unassigned sites with highest $p$-adic valuations, or all remaining sites if fewer exist. This simultaneously fixes all its layers. One may form these additional sets from the same unassigned sites independently for all primes and take their union. The resulting layer counts give the required product divisibility. The total budget is two sites for the reserved rows and at most two sites for each other row, hence $2n-2$ sites altogether.

## The uniform Hall check for bounded maxima

Fix a block of lengths $L\le M\le U$. For every $a\in[2,U]$ with at least three distinct prime factors, count one request of type $d=a/q$ as above. Write $t_d$ for the count. To allow for two arbitrary reserved sites it is enough that every nonempty set $S$ of types satisfy
$$
  \left|\bigcup_{d\in S} C_d\right| \ge 2+\sum_{d\in S}t_d,
  \qquad C_d=\{b\in I:d\mid b\}.
$$
Removing the two reserved sites loses at most two members of any union, and every subfamily of individual requests has demand at most the sum for its represented types. Hall's marriage theorem gives the required distinct representatives.

It suffices to compute lower bounds in an arbitrary subinterval of length $L$. Write $m_d=\lfloor L/d\rfloor$. Two lists meet in at most $\lceil L/\mathrm{lcm}(d,e)\rceil$ sites in this subinterval. For a stronger incremental bound, the multiples of a new label $d$ include $d k$ for $m_d$ consecutive values of $k$. The earlier list for $e$ hits exactly when $e/\gcd(d,e)\mid k$. Drop redundant multiples from this set of quotient moduli. For the subset whose accumulated least common multiple stays at most 3000, enumerate all starting residues of $m_d$ consecutive integers and take the minimum count avoiding those moduli. Subtract $\lceil m_d/q\rceil$ for every remaining quotient modulus $q$, and truncate the result below at zero. This bounds from below the number of sites added by $C_d$ for every shift.

The verifier traverses subsets by inclusion and exclusion, keeping a lower bound for the current union. For each label $i$ let $h_i$ be its guaranteed number of new sites against *all* preceding labels. Any selected future label contributes at least $h_i$ sites, regardless of which preceding labels were actually chosen. If the current union already exceeds or equals the current demand plus two and the sum of $\max(0,t_i-h_i)$ over all future labels, every descendant satisfies Hall. In the cardinality-capped test below it can also stop as soon as the current union reaches the cap plus two. Failed blocks split at their midpoint. A failed singleton raises an error. The replay covers every integer length from 2 through 2400. This includes cores for which the largest source row is strictly below the interval length.

## A second finite computation for bounded cardinalities

Fix $K=100$ and $n\le K$. In a block $L\le M\le U<2L$, classify a row as easy if one of the following holds:

1. It has at most two distinct primes.
2. The cofactor after deleting its largest full prime power is at most $L/K$.
3. Its full prime powers can be partitioned into two blocks $d,e$ with $d\le L/K$ and $e\le L/(2K-1)$.

A row outside these classes is hard. Its largest full prime power satisfies $q= a/d < UK/L <2K$. The second verifier enumerates all products up to $2K^3$ of full powers at most $2K$ with distinct bases. For each block it considers the rows up to $U$, removes the easy rows, and counts hard-cofactor requests. Allowing the smaller block to be $e$ in test 3 is exhaustive, as $L/(2K-1)\le L/K$.

Reserve the two sites covering the two chosen rows. Match the hard cofactor requests first. For any type family $S$, there can now be at most $K-2$ requests because the two reserved rows have been removed. Consequently the sufficient Hall right-hand side becomes
$$
  2+\min\left(K-2,\sum_{d\in S} t_d\right).
$$
This is the only change to the Hall test. Next assign one first block of each easy row of type 2 or 3 to an unused multiple. Each such block has at least $K$ candidates. Including the two reserved sites, at most $n$ sites will have been used through this stage, so greedy assignment succeeds. Assign the second block of a type 3 row to a fresh multiple. Each such block has at least $2K-1$ candidates, and the provisional total never exceeds $2n-2$. Finally repair all deferred full prime powers as above. This proves the result for $2400<M<2K^3$.

For $M\ge2K^3$, the elementary [wide-interval decomposition](../article_2026_12_04/wide-interval-upper.md) gives all the required easy rows with $M$ in place of $L$. Indeed, if $a<K$ take $d=a,e=1$. If some full prime power is at least $K$, use it as the deferred block, leaving $d\le M/K$. Otherwise multiply full powers until a block $e$ first reaches $K$. Then $K\le e<K^2\le M/(2K-1)$, and $d=a/e\le M/K$. Reserving the two initial sites leaves the greedy bounds above valid. This also illustrates why an arbitrarily large numerical search over interval lengths is unnecessary.

## Reproduction and scope

From this directory with Python 3.9 or later, run:

```sh
python3 -B verify_cofactor_hall.py 2400
python3 -B verify_fixed_cardinality.py 100
```

[Bounded-maximum replay](finite-cofactor-replay.txt) · [Bounded-cardinality replay](fixed-cardinality-replay.txt). The replay certificate consists of finite Hall inequalities. The use of the cofactor lists and of deferred prime-power repair is proved above. These computations have not been transcribed into Lean.
