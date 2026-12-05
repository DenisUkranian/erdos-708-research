# Strict finite bounds by lifting with two new sites

Write $T=\prod_{a\in A}a$, where $A\subseteq\{2,\ldots,M\}$, $M=\max A$, and $|A|=n$. An interval $I$ of $M$ consecutive positive integers has enough total valuation at each prime. For every positive prime-power level $p^j$ it contains at least $\lfloor M/p^j\rfloor$ multiples, the number in $[1,M]$. Hence $T\mid\prod I$. Reflection handles a negative interval and selecting zero handles an interval containing zero.

The elementary chain starts from $g(2)\le2$. For two distinct rows $a,b$, take one multiple of each. If they coincide, this site pays their least common multiple. Select a second multiple of their greatest common divisor, possible since $M\ge 2\gcd(a,b)$. The product of these sites is divisible by $ab$.

A second chain starts at the historical computer-assisted [bound at nine](../g9_12_or_13/README.md), $g(9)\le13$. This stronger starting value has its own upstream dependencies. Both chains repeatedly apply the implication below. The earlier [exact finite screen](../formalization_2026_12_04/exact-finite-screen.md) uses three-slot lifting and its large-prime and prime-unit rules. Here a branch in which every multiple of a test divisor has already been selected yields an additional factorial valuation bound.

## A saturated divisor

Let $g(n-1)\le B$ and put $K=B+2$. For a proposed removable row $a$, apply the previous bound to $A\setminus\{a\}$ inside any subinterval of $I$ of length $\max(A\setminus\{a\})$. This gives $C\subseteq I$ with $|C|\le B$ and $T\mid (\prod C)a$.

More generally, suppose $|C|\le K-s$, $T\mid (\prod C)R$, and $v_p(T)\le D_p$. A residual $R$ with at most $s$ prime factors counted with multiplicity can be paid in at most $s$ further sites. For each deficient unit of $p$-valuation, the full interval guarantees an unused multiple of $p$.

Take a divisor $d>1$ of $R$, with $s\ge1$. If some multiple of $d$ is fresh, add it and test the state $(s-1,R/d)$. Otherwise $C$ contains all the multiples of $d$ in $I$. Among them are $q=\lfloor M/d\rfloor$ consecutive multiples of $d$. Since the product of $q$ consecutive integers is divisible by $q!$, the selected product supplies at least
$$
  W_p=qv_p(d)+v_p(q!)
$$
units at each prime. The remaining deficit is at most $v_p(R)$ and at most $\max(0,D_p-W_p)$. Therefore $T\mid(\prod C)U$ for
$$
 U=\prod_{p\mid R}p^{\min(v_p(R),\,\max(0,D_p-W_p))}.
$$
If $q>K-s$, a fresh site must exist. Otherwise the verifier tests the saturated branch $(s,U)$ when $U<R$. A divisor certifies an extension only after every applicable branch succeeds. The fresh move decreases $s$, and the saturated move decreases $R$ while keeping $s$ fixed. This uses only product divisibility of the previous cover. [Lean checks of the local arithmetic](SaturationRepair.lean)

## Reducing to finitely many maxima

The preliminary divisor test first handles the prime-unit finish and uses fresh sites only when their existence is guaranteed by the length. Its threshold is $0$ if $\Omega(R)\le s$ and is infinite if $s=0$ and $R>1$. Otherwise the threshold is
$$
 E(R,s)=\min_{1<d\mid R}\max\{d(K-s+1),E(R/d,s-1)\}.
$$
At or above this length the residual can always be paid. If $p>B$ divides a row $a$, the divisor $a/p$ has at least $p>B$ multiples in $I$. Select a fresh one and pay at most one more $p$-unit. Thus any source which still requires screening consists entirely of $B$-smooth rows.

For $M\le K$ select the whole interval. For $M\ge K^3$ with $M$ smooth, start with the prime factors of the row $M$. Merge two groups whenever their product is at most $H=\lfloor M/K\rfloor$. Each initial group fits since $B\le H$. Three terminal groups with products $x,y,z$ would satisfy
$$
 M^2\ge x^2y^2z^2\ge(H+1)^3>(M/K)^3\ge M^2.
$$
The resulting at most two groups each have at least $K$ target multiples, so the two-slot extension applies. Only $K<M<K^3$ requires a finite replay.

## Screening a candidate source family

Let $H$ be the pool of $B$-smooth rows $a\le M$ with $M<E(a,2)$. The mandatory rows initially consist only of $M$. A branch tracks a mandatory subset $J\subseteq H$.

1. If $|H|<n$, the represented family is empty. At each supported prime take $D_p$ to be the sum of the mandatory valuations plus the $n-|J|$ largest valuations of optional rows. Each cap bounds every represented source.
2. The $t$ sites of highest $p$-valuation supply at least $\sum_{j\ge1}\min(t,\lfloor M/p^j\rfloor)$ valuation units. Compute the least adequate $t$ for each prime. If their sum is at most $K$, the union of the selections proves the bound.
3. Remove every row whose two-slot extension succeeds with the given caps. Every source containing that row is covered. Removing a mandatory row closes the branch. Otherwise recompute the caps and repeat until the pool stabilizes.
4. At a stable pool split the represented sources according to inclusion or exclusion of an optional row, and require both branches to close. A fully determined source on which the tests fail is reported as unresolved.

In the ascending sweep a row is eligible exactly while $a\le M<E(a,2)$. The sweep can skip any maximum with an immediately certified extension. The independent checker in C++ scans every maximum, uses additive divisibility-layer counts for the caps, and evaluates the finite repair predicate by bottom-up dynamic programming. The Python implementation uses smooth-number generation, sorted valuations, and recursive divisor tests. These are independent implementations of the same mathematical implications.

## An explicit limit of two-site extension

Let $P$ be the 1,033 primes between 10,000 and 20,000 and take **every** product of three distinct primes in $P$. Then $n=183183956$, $M=19991\cdot19993\cdot19997=7992402219811$, and every $p\in P$ has source demand $D=\binom{1032}{2}=531996$. These counts follow by trial division through the square root for the integers in the displayed interval.

Set $K=2n-1$. For any multi-prime divisor $d$ of a source row, $q=\lfloor M/d\rfloor\le 80000$. For every source prime, $W_p\le q+q/(p-1)\le80009<D-1$. Saturation of $d$ therefore leaves every residual exponent intact, and the count of multiples of $d$ is too small to guarantee a fresh site. A pair of distinct source primes cannot pass the one-slot test: the only divisor which could leave residual 1 is the whole pair. On a triple with two slots, a single-prime first divisor leaves precisely such a pair, and every larger divisor fails its saturated branch. Thus the extension test fails for every complete row. The bound from highest-valuation sites fails as well. The supply it assigns to $t$ sites is at most $t+M/(p(p-1))\le t+80009$. Its total required number of sites is at least $3n-1033\cdot80009=466902571>2n$. This failure holds for the exact source and exact valuation caps, so branching on its membership cannot remove it.

This particular source **does have a strict cover**. Reserve a multiple of one complete triple. Split every remaining triple into its two smaller primes, treated as a pair block $d$, and its largest prime as a deferred request. For each pair use targets divisible by $d$ with no other prime from $P$. Distinct pair labels have disjoint target sets. With $N=M/d>19900$, each pair has, even after discarding the reserved site, at least
$$
 \lfloor N\rfloor-\sum_{p\in P\setminus\operatorname{supp}(d)}\lceil N/p\rceil-1
 \ \ge\ (1-1033/10000)N-1035\ >\ 1031
$$
candidates. At most $1031$ triples contain any given pair. Place the copies of each pair at distinct targets. Pay at most one further site per deferred prime, since the whole interval supplies the target demand. The total is at most $1+2(n-1)$. This example isolates the need for a joint placement argument beyond the finite recurrence.

## Recorded finite ranges

| Starting bound | Verified consequence | Nontrivial interval lengths screened | Membership splits |
|---|---|---:|---:|
| Elementary $g(2)\le2$ | $g(n)\le2n-2$ for $2\le n\le43$ | 58,750 | 2,229 |
| Historical $g(9)\le13$ | $g(n)\le2n-5$ for $9\le n\le47$ | 71,842 | 24,677 |

Each report counts lengths summed over its own cardinalities. The compact records include all terminal reasons by size and hashes of the ordered length outcomes. The Python checker also verifies 1,496 positive extension certificates against direct subset searches on small translated intervals and tests the genuine one-slot obstruction $A=\{2,3,6\}$, $I=[1,6]$, $C=\{6\}$. The independent C++ run reproduced the seven per-size fields common to both implementations, including the number of individual membership splits. The finite enumeration runs as ordinary code. The Lean modules check local arithmetic and the recursive repair interpretation. [Python checker](strict_lifting.py) · [Independent C++ checker](finite_lifting_independent.cpp) · [Elementary record](finite-elementary.tsv) · [Sharper record](finite-sharp.tsv) · [Repair strategy](RepairStrategy.lean)

From this directory, reproduce the two compact records with Python 3.9 or newer.

```sh
python -B strict_lifting.py --base-n 2 --base-bound 2 --max-n 43 --output /tmp/ep708-elementary.json --tsv /tmp/ep708-elementary.tsv
cmp finite-elementary.tsv /tmp/ep708-elementary.tsv
python -B strict_lifting.py --base-n 9 --base-bound 13 --max-n 47 --output /tmp/ep708-sharp.json --tsv /tmp/ep708-sharp.tsv
cmp finite-sharp.tsv /tmp/ep708-sharp.tsv
```

The C++ verifier also completed the sharper chain through $n=53$, with 108,014 nontrivial lengths and 9,844,282 membership splits across the chain. This gives $g(53)\le101$ under the same $g(9)\le13$ starting bound. The table above records the shorter range for which the Python and C++ per-size results were compared. [Full C++ output](finite-sharp-cpp.txt).

```sh
c++ -O2 -std=c++17 finite_lifting_independent.cpp -o /tmp/ep708-lift
/tmp/ep708-lift 9 13 53 > /tmp/ep708-sharp-cpp.txt
cmp finite-sharp-cpp.txt /tmp/ep708-sharp-cpp.txt
```
