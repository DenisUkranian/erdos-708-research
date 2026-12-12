---
title: "A square-root deficit for the Erdős–Surányi interval product problem"
author: "Denis Paliy · AI-assisted research draft"
date: "12 December 2026"
---

**Status.** Proposed proof for independent review. The [Lean development](../lean/src/RootConclusion.lean) now proves the theorem, with a separate elementary sieve argument. This draft and its PDF predate the completed formal proof. The argument gives an unspecified absolute constant.

## Statement and inputs

For a set $A\subseteq\{2,\ldots,M\}$ of size $n\ge1$ and an interval $I$ of $M$ consecutive integers, write $\tau_I(D)$ for the minimum size of a subset whose product is divisible by $D$. Let $g(n)$ be the maximum of $\tau_I(\prod A)$ when $M=\max A$. We use the at-most convention.

**Claim.** There exists $c>0$ such that for every such instance
$$
 \tau_I(\prod A)\le 2n-c\sqrt n.
$$
Together with the known lower bound $g(n)>2n-\sqrt{6n}+1/2$, this yields $2n-g(n)=\Theta(\sqrt n)$.

We use three prior results from this project. All paths below refer to [revision b6a5616](https://github.com/DenisUkranian/erdos-708-research/tree/b6a56168d1aa5ea8de9b36236b1b273a1da56aa4), under `lean/src/`.

* The strict bound $\tau_I(\prod A)\le 2n-1$ (StrictResult), and for $M\ge(2n)^5$ a saving of at least $\lceil\lfloor\sqrt n\rfloor/4\rceil$ (WideFinal).
* The capped interval comparison (CappedGap, proved in StrictResult), stated explicitly below.
* The lower bound (SquareRootLimit and its imports). The split-band construction is credited in the [proof guide](https://github.com/DenisUkranian/erdos-708-research/blob/b6a56168d1aa5ea8de9b36236b1b273a1da56aa4/lean/SQUARE_ROOT.md).

The LP and residual costs come from [An integral bound for Erdős Problem 708](EP708_Integral_Bound.pdf), building on [@begcdn's sampling](https://github.com/begcdn/erdos-708). We use the idea of keeping the unused remainder from [devvv1337, Section 2](https://github.com/devvv1337/mathematical-results/blob/7f3198748c37fcaeef919938aa8344ac49feb9a2/erdos-708/power-saving/proof.pdf). This draft was developed with OpenAI Codex. The main new steps count rows by differences of marked sites and recover the contribution of large primes by sieving the quotients of multiples.

## 1. Choosing the counterexamples

It suffices to treat positive intervals. Reflection preserves divisibility, and a zero alone suffices. Suppose the claim fails. For integers $C\to\infty$ choose a counterexample of least size $n$ to the bound $2n-\lceil\sqrt n/C\rceil$, allowing every $M\ge\max A$. Set
$$
 K=\lceil\sqrt n/C\rceil,\quad m=2n-K,\quad R=\sqrt M.
$$
The prior bounds give $K\ge2,\ n>C^2,\ M<(2n)^5$ for large $C$. Hence $K=o(\sqrt n)$ and $K=o(R)$. All asymptotic statements below are uniform along this sequence.

Choose a divisor $D\mid\prod A$ minimal under divisibility with $\tau_I(D)>m$. Write $P$ for its prime support, $E_p=v_p(D)$, and allocate the exponents in any way to write $D=\prod_{a\in A} b_a$, $b_a\mid a$. The $b_a$ may repeat. At every prime power the interval contains at least as many multiples as $[1,M]$, giving full supply.

**Private primes.** If $E_q=1$, take its allocated row $b_a=qd$. Then $q\le 2n$. Indeed, by induction on size, $D/b_a$ can be covered in the same interval at cost at most $m-1$, since the ceiling increases by at most one. If a multiple of $qd$ is free, add it. Otherwise the selected product is already divisible by $q(D/b_a)$, by coprimality. If $q>2n$, at least $q$ multiples of $d$ are available in the interval so one is free. Adding it gives a contradiction. Thus only $O(n/\log n)=o(n)$ rows carry a private prime.

**Multiplicity.** A cover of $D/p$ with at most $m$ sites has exactly $m$ sites and exactly $E_p-1$ units at $p$, since one more site suffices. Allocate $D/p$ to these sites. The smallest allocated factor $d$ satisfies $d\le M^{n/m}$. Its site is not divisible by $pd$, since all available units at $p$ were allocated. A free multiple of $pd$ could replace this site. Therefore
$$
 E_p-1\ge\lfloor M/(pd)\rfloor,\qquad
 E_p> R\,M^{-K/(2m)}/p=(1-o(1))R/p .
$$
Put $B=K+n^{1/4}=o(\sqrt n)$. There are only $O(B)$ private primes $p\le R$. If there are any then $R\le 3n$. They lie within $O(R K\log n/n)=O(K\log n)$ of $R$. Enlarge this interval to an integer length $L_0\asymp B\log n$. It contains $O(L_0/\log L_0)=O(B)$ primes by (2) in the appendix with parameter $Y=L_0$, adding back the primes below the sieve cutoff.

## 2. A bound on three nonnegative remainders

Minimize $\sum_{x\in I}X_x$ with $0\le X_x\le1$ and $\sum_x v_p(x)X_x\ge E_p$ for $p\in P$. Choose an optimal vertex and optimal rational dual prices $z_p$ in $[0,1]$, zero off $P$. Prices above one can be cut to one by full supply. Write
$$
 f(t)=(t-1)_+,\quad G(t)=\min(1,f(t)),\quad
 W(x)=\sum_p z_p v_p(x),\quad V(x)=\sum_p\min(1,z_p v_p(x)).
$$
The optimum is $\sum_p E_p z_p-\sum_I f(W)$ by duality. On the fractional columns $W(x)=1$ by complementary slackness. The tight valuation rows restricted to those columns have full column rank by extremality. Choose a square basis. Each basis row receives a positive integer contribution from the fractional columns, by subtracting the integral columns from the tight demand. Thus the sum of fractional variables is at least the sum of basis prices. Rounding up costs at most $\sum_{p\in P}(1-z_p)$. Since the result costs at least $m+1$,
$$
 \sum_I f(W)+\sum_{a\in A}(2-W(b_a))-\sum_{p\in P}(1-z_p)\le K-1.
$$

Put $H=G(W)-G(V)$ pointwise. With $U=W-V$, one has $H=\min(U,(2-V)_+)$, since $U>0$ implies $V\ge1$. The capped comparison gives
$$
 F:=\sum_I f(V)-\sum_{a=1}^M(V(a)-2)_+\ \ge\ S/2,\qquad
 S:=\sum_I G(V).
$$
This is exactly the integer-scaled comparison after clearing denominators. Also $f(W)-f(V)=U$ and $\sum_I U\ge\sum_{a\le M}U(a)$ by counting multiples at each layer. Hence the uncapped difference is at least $F+\sum_{a\le M}H(a)$.

For $q\in P$, let
$$
 h_q=\sum_{j\ge2,\ q^j\le M}H(q^j)+
 \sum_{\substack{p\in P,\ p\ne q,\ j\ge2\\p^j q\le M}}H(p^j q),\qquad
 \delta_q=\max_{1\le d\le M/q}G(V(d)).
$$
Set $u_q=\min(1-z_q,h_q)$, $w_q=\min(1-z_q-u_q,\delta_q)$, $c_q=1-z_q-u_q-w_q$. All lists for $h_q$ are disjoint, so
$J=\sum_{a\le M}H(a)-\sum_q u_q\ge0$.
It includes every unlisted term and every $h_q-u_q$.
For $w_q\ge t>0$, a maximizing $d$ supplies at least $q$ sites with $G(V)\ge t$. If there are $N_t$ such sites, at most $\pi(N_t)\le N_t/3+O(1)$ primes qualify, by counting classes modulo six. Integration gives $\sum w_q\le S/3+O(1)$.

Define $T(b)=\sum_{p\mid b}v_p(b)c_p/E_p$ for allocated products and their divisors, and $e(b)=(2-W(b))_+-T(b)$. Using $\sum_a T(b_a)=\sum c_p$ and $\sum_a(W(b_a)-2)_+\le\sum_{i\le M}(W(i)-2)_+$ by distinctness, we obtain
$$
 F-S/3+J+\sum_{a\in A}e(b_a)\le K+O(1). \tag{A}
$$

## 3. Paying for rounding row by row

If $c_q>0$, then with $k=\lfloor\log_q M\rfloor$
$$
 c_q\le 2-(k+1)z_q,\qquad
 c_q\le 2-z_q-W(d)\quad(1\le d\le M/q).
$$
Indeed $h_q<1-z_q$, so the top pure power gives $h_q\ge kz_q-1$. Every positive excess $jz_p-1$ from $p^j\Vert d$ is paid by $H(p^j q)$ if $p\ne q$, since truncation at $1-z_q$ would exhaust the budget. For $p=q$ use $H(q^{j+1})$. Thus $h_q\ge U(d)$, and $\delta_q<1$ gives $\delta_q\ge V(d)-1$. In particular $c_p\le(2-W(b))_+$ whenever $p\mid b$. If $d\le R$, testing at $d^2/p$ gives $c_p\le2(1-W(d))_+$ for $p\mid d$.

Write $\mu(b)=\sum_{p\mid b}v_p(b)/E_p$. On factors with $E_p\ge3$ the contribution is at most $\log_R b/3+o(1)$ uniformly for $b\le M$. Indeed primes below $R/(\log R)^2$ contribute $O(1/\log R)$ by multiplicity, and above this cutoff there are at most two occurrences, each with $\log_R p=1-o(1)$. The same reasoning gives $\mu(b)=O(1)$ always. We can therefore discard the $O(B)$ rows carrying a private prime at most $R$ at total cost $O(B)$ in (A).

For every remaining $b=b_a$ we show $e(b)\ge0$.

* If all primes are at most $R$, each has $E_p\ge2$. Those with $E_p=2$ exceed $R/(2+o(1))$. With at most one such occurrence, $\mu(b)\le5/6+o(1)$ using the bound on the remaining product (at most $(2+o(1))R$ if one occurs). Thus $e(b)\ge(1/6-o(1))(2-W(b))_+$.
* With two such occurrences write $b=pq r$, allowing $p=q$, where $r\le4$. If either of the two costs vanishes, or every cost on $r$ vanishes, the positive-cost fractions sum to at most one. Otherwise $z_p,z_q<2/3$ by the top-power test. The only possible base on $r$ is 2 or 3, with positive cost, hence price $o(1)$ by that test. Thus $W(b)+T(b)\le1+(z_p+z_q)/2+o(1)\le5/3+o(1)$.
* If $b=qd$ with $q>R$, then $d<R$. For $W(d)\ge1$ the square test makes $T(d)=0$, so the single cost at $q$ suffices. Otherwise $T(d)\le1-W(d)$ by the square test if $\mu(d)\le1/2$. The only possible exception is $d=2p$ with $E_p=2$. If either cost vanishes, use the same test on positive costs only. If both are positive, $z_p<2/3,\ z_2=o(1)$, so $T(d)\le(1-z_p)/2+o(1)\le1-W(d)$. Now use $c_q/E_q\le1-z_q$.

Since $F\ge S/2$, (A) proves
$$
             F+S+J+\sum_a e(b_a)_+ = O(B). \tag{B}
$$

## 4. A uniform bound for small arguments

We first prove that for every fixed $\epsilon>0$,
$$
 jz_p\ge1+\epsilon,\quad p^j\le M
 \quad\Longrightarrow\quad M/p^j=O_\epsilon(B). \tag{C}
$$
Suppose along a subsequence $N=\lfloor M/p^j\rfloor$ satisfies $N/B\to\infty$. Take $N$ consecutive quotients $y$ of multiples of $p^j$ in $I$, with uniform probability. Put
$$
 Y(y)=\sum_{r\le\sqrt N,\ r\ne p}z_r{\bf1}_{r\mid y},
 \qquad \nu=\sum_{r\le\sqrt N,\ r\ne p}z_r/r
$$
where $r$ runs over primes. Counting multiples and pairs of multiples gives
$\mathbb E Y\ge\nu/2$, $\mathbb E Y^2\le2\nu+2\nu^2$, since products of two distinct bases here are at most $N$. Also $\mathbb E\min(1,Y)\le S/N=o(1)$ because the contribution at $p$ is saturated. Cauchy–Schwarz gives
$$
 \nu^2/4\le\mathbb E\min(1,Y)\cdot\mathbb E(Y+Y^2)
 \le o(1)(4\nu+2\nu^2).
$$
Consequently $\nu=o(1)$.

Take $l=4$ for odd $p$, and $l=9$ for $p=2$. Over $1\le v\le N/l$ the mean of
$\sum_{r\le\sqrt N,r\ne p}z_r v_r(lv)$
is at most $8\nu$, by summing geometric series and including the two fixed factors of $l$. The proportion with a prime divisor of $v$ above $\sqrt N$ is at most
$\sum_{\sqrt N<r\le N}1/r=\log 2+o(1)$ by Mertens' theorem. Thus for a positive proportion of $v$ the total weight away from $p$ is at most $1/2$. At each $p^jlv$ we have $H\ge\min(\epsilon,1/2)$. These distinct numbers have two squared bases, hence are outside all lists $h_q$. This contradicts $J=O(B)$ and proves (C).

Uniformly for $d\le R$, counting multiples gives $G(V(d))\le S/\lfloor R\rfloor=o(1)$. There can be at most one base with uncapped weight above one, and by (C) its excess is $o(1)$, since $M/d\ge R$ and $R/B\to\infty$. We have proved
$$
                         W(d)\le1+o(1)\qquad(d\le R). \tag{D}
$$
In particular fixed integers have weight $o(1)$, by raising them to arbitrarily large fixed powers.

## 5. Nearly all rows have large weight

Discard all $o(n)$ rows with a private prime. By (B), outside another $o(n)$ rows we have $e(b)=o(1)$ uniformly, for example by discarding those above $\sqrt{B/n}$. We show $W(b)\ge2-o(1)$.

For all-small bases with at most one occurrence of multiplicity $E_p=2$, this follows from Section 3. With two such occurrences the residual factor is at most four and has weight $o(1)$ by (D). Then $W(b)+T(b)\le1+(z_p+z_q)/2+o(1)$, forcing both prices to approach one since $W(b)+T(b)\ge2-e(b)$.

If $b=qd$, $q>R$, then $z_q+c_q/E_q\le(1+z_q)/2$. When $d$ has no base with $E_p=2$, the square test gives
$$
 W(d)+T(d)\le W(d)+(2/3+o(1))(1-W(d))_+ .
$$
By (D) this is at most $1+o(1)$, and reaching $1-o(1)$ requires $W(d)\ge1-o(1)$. If such a base $p$ occurs, $d=p$ or $2p$, and $W(d)+T(d)\le(1+z_p)/2+o(1)$. Thus again $z_q$ and $W(d)$ approach one. In particular $W(a)\ge W(b_a)\ge1.95$ for $n-o(n)$ original rows.

## 6. Counting rows by differences

Mark the sites $x\in I$ with $V(x)\ge1.1$. There are at most $10S$. If $a\le M$ has a proper positive divisor $d$ with $V(d)\ge1.1$, write $I=(s,s+M]$ and put
$$
                y=d\lfloor s/d\rfloor+a .
$$
Both $y-d,y$ are marked sites since $a\ge2d$. From this pair we recover $d$ by subtraction, and then $a$ from $y$. Thus at most $\binom{\#\text{marked sites}}2=O(B^2)$ distinct rows have such a divisor. This injection is formalized in [HotDifferences](../lean/src/HotDifferences.lean).

We remove one more family. For each prime admitting a power $p^j\le M$ with $jz_p\ge1.65$, take the least such $j$. With $L=\min(2,jz_p)$,
$$
 h_p-u_p\ge H(p^j)+H(p^{j-1})-(1-z_p)
 \ge 2L-3\ge0.30 .
$$
Here $j\ge2$ and $H(p)=0$. There are $O(B)$ such primes by (B), each accounting for $O(B)$ multiples by (C).

Now consider a remaining row of weight at least $1.95$. If $p^j\Vert a$ has $1\le t=jz_p<1.65$ with $j\ge2$, then
$$
 V(a/p)\ge t/2+\min(1,1.95-t)\ge1.125.
$$
This is already excluded. Hence $V(a)=W(a)$. If $a$ has at least three prime factors with multiplicity, write $a=uvw$ with all factors at least two. Then
$V(uv)+V(vw)+V(wu)\ge2V(a)$ by applying the inequality to each capped base. A proper divisor again has weight at least $1.1$. See [HotWeight](../lean/src/HotWeight.lean) for this argument. A single prime base contributes at most one. It follows that **$n-o(n)$ rows are products of two distinct primes with both prices at least $0.95$**, since $B^2=o(n)$.

## 7. Bounding the number of prime pairs

Let $\mathcal P_*=\{p\le R:z_p>4/5\}$. We claim
$$
                  \sum_{p\in\mathcal P_*} R/p=O(B). \tag{E}
$$
Indeed $H(p^2)-u_p\ge3z_p-2>0.4$, so there are $O(B)$ such primes. By (D) each exceeds $\sqrt R$. For every composite $t\le R/p$, we have $t<p$, $V(t)\le W(t)\le1-z_p+o(1)$ by (D) at $pt$. Hence $H(p^2t)\ge1/2$. These numbers are unlisted, and distinct across $p$ since $p^2p'^2>M$. Counting the even composite multipliers gives (E).

The appendix now applies by (B), (D), (E), since $B=o(R)$. It gives $F\ge(3/5)|Q|-O(S)$, where $Q$ contains every prime above $R$ appearing in a remaining pair. By (B), $|Q|=O(B)$. Every remaining pair uses two primes from $\mathcal P_*\cup Q$. There are only $O(B^2)=o(n)$ such products, contradicting Section 6.

This completes the proposed argument. It does not give the particular constant $1/20\,000\,000$.


## Appendix. Recovering the contribution of large primes

Let $I$ consist of $M$ consecutive positive integers, $R=\sqrt M$, and
$z_p\in[0,1]$ for primes $p\le M$, zero otherwise. Use $f,G,W$ as in Section 2. Write
$$
  V_p(x)=\min(1,z_pv_p(x)),\quad V(x)=\sum_p V_p(x),\quad
  V_0(x)=\sum_{p\le R}V_p(x),.
$$
Put $\mathcal B=\{p\le R\text{ prime}:z_p>4/5\}$ and assume $W(u)\le 1.01$ for $u\le R$ and $\sum_{p\in\mathcal B}1/p\le\eta$. As before set
$$
 S=\sum_{x\in I}G(V(x)),\quad
 Q=\{q>R\text{ prime}:z_q>4/5,\quad dq\le M
                    \text{ for some }d\text{ with }V(d)>4/5\}.
$$

**Claim.** For $R$ sufficiently large and $1+S\le\eta R$ with an
absolute sufficiently small $\eta>0$, we have
$$
 \sum_{x\in I} f(V(x))-\sum_{a\le M}(V(a)-2)_+
 \ \ge\ \frac35|Q|-O(S).                                             \tag{1}
$$
The implied constant is absolute.

### A uniform estimate on rough quotients

There exist absolute constants $L\ge2$ integral, $c_0,C_0>0$, and $Y_0\ge2$
such that if $Y\ge Y_0$, $N\ge Y/2$, and $J$ is any interval of $N$
consecutive positive integers, then
$$
 c_0\,N/\log(2Y)\ \le\
 \#\{m\in J:p\nmid m\text{ for every prime }p\le Y^{1/L}\}
 \ \le\ C_0\,N/\log(2Y).                                               \tag{2}
$$

For completeness we give a short elementary sieve argument. Use the
Mertens bounds $\prod_{p\le u}(1-1/p)\asymp1/\log(2u)$ and
$\sum_{\sqrt u<p\le u}1/p=O(1)$ for $u\ge2$.
These follow from $\sum_{p\le u}\log p=O(u)$ by partial summation for
$\sum_{p\le u}(\log p)/p=O(\log(2u))$. For the first bound the inverse
product dominates $\sum_{m\le u}1/m$. For the reverse bound compare
it with $\zeta(1+1/\log u)\le 1+\log u$. The logarithm of the
ratio of the two finite Euler products at $1$ and $1+1/\log u$
is at most $2\sum_{p\le u}(\log p)/(p\log u)=O(1)$.
The Chebyshev bound on $\sum_{p\le u}\log p$ follows by summing
the dyadic bounds obtained from the prime divisors of
$\binom{2m}{m}\le4^m$.

Put $Z=Y^{1/L}$. Split the primes up to $Z$ into the nonempty blocks
$Z^{2^{-j-1}}<p\le Z^{2^{-j}}$, $j\ge0$.
In each block the sum of reciprocals is bounded by an absolute $B$,
and the product of the local factors $1-1/p$ is at least
$b_0=\exp(-2B)>0$. Fix an integer $k$ so large that
$$
 \sum_{j\ge0} \frac{B^{2(k+j)}}{(2(k+j))!\,b_0}<1/4
$$
and then choose $L\ge 8(k+1)$.

Let $I_j(m)$ be the indicator that no prime in block $j$ divides $m$.
Let $U_j,L_j$ be the inclusion-exclusion sums through orders $2(k+j)$
and $2(k+j)-1$, respectively. The Bonferroni inequalities give
$L_j\le I_j\le U_j$ and $U_j\ge0$.
By telescoping the difference of products,
$$
 \prod_j U_j-\sum_j (U_j-L_j)\prod_{i\ne j}U_i
       \le\prod_j I_j\le\prod_j U_j .
$$
Evaluate these expressions in the independent model in which
$p\mid m$ has probability $1/p$. If $P_j$ is the model mean of
$I_j$, then $P_j\ge b_0$,
$0\le\mathbb E(U_j-L_j)\le B^{2(k+j)}/(2(k+j))!$.
The upper model mean is at most $e^{1/4}\prod_j P_j$, while the lower
model mean is at least $(3/4)\prod_j P_j$, by independence
across blocks and $\mathbb E U_j\ge P_j$.

Every squarefree divisor appearing in the expansions is at most
$$
 Z^{\sum_{j\ge0}2(k+j)2^{-j}}=Z^{4(k+1)}\le\sqrt Y.
$$
Within each product the coefficient of each divisor has absolute value at
most one by the disjoint blocks. There are $O(1+\log\log(3Y))$ products.
Counting multiples in $J$ changes the predicted total $N$ times the
model mean by $O(\sqrt Y(1+\log\log(3Y)))=o(N/\log(2Y))$.
Mertens' product bound now proves (2).

As a consequence, for $Y\ge Y_0$, $N\ge 2Y^2$, there are
$\gg N/\log(2Y)$ integers in $J$ having no prime divisor up to
$Z=Y^{1/L}$ and at most $C_1$ distinct prime divisors in $(Z,Y]$,
where $C_1$ is absolute. For each prime $Z<p\le Y$ the
quotients of its multiples in $J$ form an interval of length at least
$Y$ and at most $2N/p$, so the upper bound of (2) applies to
the quotients. Sum over $p$, using $\sum_{Z<p\le Y}1/p=O_L(1)$,
and apply Markov's inequality to remove at most half the lower count.

### Paying the source excess above the square root

We claim that
$$
 \sum_{d\le R}\frac{M}{d\log(2R)}G(V(d))\ \ll\ S .                         \tag{3}
$$
Here and below all implied constants are absolute. For any $d\le R$
there are at least $\lfloor R\rfloor$ multiples of $d$ in $I$,
so by monotonicity
$$
 G(V(d))\le S/\lfloor R\rfloor=:\delta,\qquad V(d)\le1+\delta ,
$$
where we take $\delta<1/100$. Write $N_d$ for the number of these
multiples, so $N_d\ge M/(2d)$.

**Cofactors with no prime above $R^{.98}$.** For each $d$ of this
kind, consider the consecutive quotients $m$ with $x=dm\in I$.
Apply (2) with $Y=R^{.01}$, $Z=Y^{1/L}$, to get
$\gg N_d/\log(2R)$ quotients free of primes up to $Z$.
We can further require that $m$ has at most $C_2$ distinct prime
divisors in $(Z,R^{.98}]$, for an absolute $C_2$. Indeed, for each
prime $p$ in this range the interval of quotients after dividing
by $p$ has length at least $\lfloor N_d/p\rfloor\ge Y/2$ and at
most $2N_d/p$. The upper bound in (2) applies to it. By the Mertens
bounds, the sum of $1/p$ in this range is bounded by an absolute
constant, so the assertion follows by Markov's inequality.

Each $x$ occurs on only a bounded number of these lists. The part
of $d$ supported on primes up to $Z$ is fixed by $x$, since $m$
is free of these primes. The other prime factors of $d$ have
multiplicity at most $100L$ in total, and there are at most
$100L+C_2$ choices of their bases among the primes dividing $x$ in
$(Z,R^{.98}]$. This gives a bound independent of $R,x$.
Since $G(V(x))\ge G(V(d))$, counting the lists proves this part of (3).

**Cofactors with a prime $p>R^{.98}$.** Write $d=pa$, $a\le Y=R/p<R^{.02}$.
By hypothesis $10V(a)\le W(a^{10})\le1.01$, so $V(d)>1$ forces $z_p>4/5$ and $p\in\mathcal B$.

For each such $d$ with positive excess keep the $\gg N_d/\log(2Y)$
quotients $m$ obtained in the consequence of (2) with $Y=R/p$.
This is valid since $N_d\ge\lfloor R\rfloor\ge 2Y^2$.
If $1\le Y<Y_0$ keep all quotients instead.

Discard sites $x=pa m$ divisible by any prime $p'\in\mathcal B$
with $R^{.98}<p'<p$. Such a prime is coprime to $pa$, so it must
divide $m$. The interval of quotients obtained by dividing its
multiples by $p'$ has length between $Y/2$ and $2N_d/p'$ when
$Y\ge Y_0$ (increase $Y_0$ to at least 4), since
$N_d/p'\ge\lfloor R\rfloor/p'>Y-1$. Thus (2) bounds the number lost
by $O(N_d/(p'\log(2Y)))$ for each $p'$. For bounded $Y$
the same upper bound follows directly from counting multiples.
As
$$
  \sum_{p'\in\mathcal B\text{ prime}}1/p'
       \le\eta ,
$$
choosing $\eta$ small enough leaves $\gg N_d/\log(2Y)$ sites
for each $d$.

Every retained $x$ determines $p$ uniquely as its least prime divisor
above $R^{.98}$ lying in $\mathcal B$. For bounded $Y$ the number
of choices of $a$ is bounded. Otherwise all prime factors of $x/p$
up to $Y^{1/L}$ belong with full multiplicity to $a$, and the
remaining factors of $a$ have at most $L$ prime factors with
multiplicity. The number of choices of their bases is at most $L+C_1$.
Consequently $x$ again lies in boundedly many lists.
Counting these sites proves the second part of (3).

For every prime $q>R$, every $d\le M/q$ has $d\le R$ and
$V(qd)=z_q+V(d)$. Since $V(d)\le1+\delta$ and $z_q\le1$,
$(V(qd)-2)_+\le G(V(d))$.
By Chebyshev's upper bound $\pi(M/d)\ll M/(d\log(2R))$ for $d\le R$.
Thus (3) proves
$$
 E=\sum_{R<q\le M\text{ prime}}\sum_{d\le M/q}(V(qd)-2)_+\ll S .           \tag{4}
$$

### Adding back the large primes

Apply the original capped comparison of Section 3 with all prices
above $R$ set to zero. In particular,
$$
 \sum_{x\in I} f(V_0(x))\ge \sum_{a\le M}(V_0(a)-2)_+ .
$$
Every $a\le M$ contains at most one prime above $R$, with exponent
one, so the increase on the right when changing $V_0$ to $V$
is at most $E$.

For each $q\in Q$, choose a witnessing cofactor $d$ and one multiple
$x_q$ of $qd$ in $I$. Then $V_0(x_q)\ge V(d)>4/5$.
Even if many $q$ choose the same site, the increments of $f$ are
nondecreasing in the initial weight, so
$$
 \sum_{x\in I}(f(V(x))-f(V_0(x)))
 \ge\sum_{q\in Q}(f(V_0(x_q)+z_q)-f(V_0(x_q)))\ge\frac35 |Q|.
$$
Together with (4) this proves (1).
