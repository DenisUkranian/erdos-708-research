# Exact covers from 199/200 of the quadratic length

**Theorem.** For all sufficiently large $n$, let $A\subseteq[2,M]$ be a set of $n$ integers and let $I$ be any interval of $M$ consecutive positive integers. If
$$
 M\ge (199/200)n^2,
$$
then some $B\subseteq I$ has $|B|\le 2n-1$ and $\prod_{a\in A}a\mid\prod_{b\in B}b$.

The [quadratic-range proof](quadratic-exact.md) covers $M\ge n^2$. We prove the remaining range. The factorization and second-moment matching start from the decomposition of Wang and Hu used there. The new step is to assign a small fraction of the first factors in advance. Their positions leave sufficient unused multiples of the most heavily requested remaining factors.

## 1. Factorization and notation

Write $T=\sqrt M$, $L=\lfloor T\rfloor$ and $k=n-L$. For all sufficiently large $n$ in this range,
$$
 1\le k\le 0.00251n,\qquad (199/200)n^2\le M<n^2.
$$

If a source row has a prime divisor $p>L$, then $p>T$, it occurs to exponent one, and we write the row as $pc$ with $c\le L$. Call $p$ its first factor. These are the $\ell$ rows whose first prime will be supplied at the end.

Among the remaining rows, there are $m$ ordinary rows. Each has a chosen decomposition into two factors at most $L$, including the factor $1$ when appropriate. The other $r=n-m-\ell$ rows have composite first factors. For such a row $a$, let $d$ be its least divisor larger than $L$ and write $a=dc$. Its proper divisors are at most $L$, $c\le L$, and $d\le M^{2/3}$. For the last assertion, start with the individual prime factors of $a$ and merge two blocks whenever their product is at most $M^{2/3}$. Three terminal blocks are impossible since the product of their three pair products would exceed $M^2$. Since $a$ is nonordinary, a terminal block exceeds $L$.

Write $p_d$ for the smallest prime dividing $d$, $u_d=d/p_d$ for its largest proper divisor, and $H_d=M/d$. Then $\sqrt d\le u_d\le d/2$, and every cofactor $c$ paired with $d$ satisfies $c\ge u_d$. In fact, if $c<u_d$, then $p_dc<d$. If $p_dc\le L$, the factorization $u_d(p_dc)$ makes $a$ ordinary. Otherwise $p_dc$ contradicts the minimality of $d$. If $m_d$ rows have first factor $d$, distinctness of their cofactors gives
$$
 m_d\le \lfloor H_d\rfloor-u_d+1. \tag{1}
$$

A remaining factor $x\le L$ is called long if $M/(2n)<x$. Let $C_x$ be its set of multiples in $I$. For long $x$, let $q_x=\lfloor M/x\rfloor$, let $s_x$ count its occurrences as a cofactor from the $\ell+r$ nonordinary rows, and let $b_x$ count its occurrences in the ordinary pairs. The first factors paired with $x$ are distinct integers larger than $L$ and at most $q_x$. Consequently
$$
 q_x\ge L+s_x,\qquad q_x<2n. \tag{2}
$$
Ordinary rows give $b_x\le m+1$ because only the row $x^2$ can use $x$ twice. For any two distinct labels $x,y$, their combined ordinary demand is at most $m+3$: the only rows contributing twice have products $x^2,xy,y^2$. Finally $b_x+s_x\le q_x+1$, with the extra one needed only if the ordinary pair $(x,x)$ occurs. This follows by counting distinct source multiples of $x$.

Call a long label upper if $x>T/\sqrt2$. No upper label divides a composite first factor $d$. Otherwise $x$ is a proper divisor of $d$, so $u_d\ge x$, and that row would satisfy $dc\ge 2x^2>M$.

## 2. Matching the composite first factors

For a composite label $d$, let $N_d$ count its candidates after deleting forbidden sites, and let $N_{de}$ count common candidates of distinct labels $d,e$. Neither composite label divides the other since both exceed $L$ and their proper divisors are at most $L$. In particular,
$$
 N_{de}\le \frac{M u_d}{de}+1. \tag{3}
$$

Suppose $m'_d$ requests remain for each label. Put
$$
 E_d=\sum_{e\ne d}\frac{m'_eN_{de}}{N_dN_e}.
$$
If $m'_d/N_d+E_d\le1$ for each active label, Hall's condition holds. For any collection of labels use the sum of their candidate indicators weighted by $m'_d/N_d$. Its sum is the number of requests and its sum of squares is at most that number by the row bounds. Cauchy–Schwarz then gives a union at least as large as the number of requests. An arbitrary subset of individual requests has the same union as its represented labels and no greater demand.

We use this matching test in two forms.

**A small prescribed fraction.** In addition to at most one site reserved for a complete row, suppose some requests are already assigned at distinct sites and all of these sites are forbidden to subsequent assignments. For each $d$, let $a_d$ count the prescribed requests of that label and let $h_d$ count prescribed sites of other labels divisible by $d$. Suppose $a_d\le .07H_d$ and $h_d\le .05u_d$. Then all remaining requests can be matched. Indeed, by (1),
$$
 N_d\ge .88 H_d-2,\qquad N_d-m'_d\ge .95u_d-2,\qquad N_d\le H_d+1.
$$
The subtraction of $a_d$ reduces supply and demand together. All active $H_d\ge M^{1/3}$ and $u_d\ge\sqrt{L+1}$ tend uniformly to infinity. By (3), $e\le M^{2/3}$ and $d=u_dp_d$,
$$
 \frac{E_d}{1-m'_d/N_d}
 \le \frac{1+o(1)}{.88^2\cdot .95}
      \left(\frac{n-m'_d}{d}+\frac{n}{u_d M^{1/3}}\right).
$$
If a row bound failed, put $z=d/n$, $a=m'_d/n$ and $\lambda=M/n^2$. The last estimate would force $1-a\ge .73z$ for large $n$, since its second summand is $o(1)$. In particular $z\le 100/73$, so $p_d/M^{1/3}=o(1)$ since $p_d\le\sqrt d$. Using (3) again, this time keeping $\sum_{e\ne d}m'_e\le n-m'_d$ in the bound on $E_d$, gives
$$
 \frac{m'_d}{N_d}+E_d
 \le \frac{z(1+.76a)}{2\cdot .88^2\lambda}+o(1).
$$
Since $a\le 1-.73z$, the numerator is at most $z(1.76-.5548z)$. This function increases on $[0,100/73]$ and is at most $100/73$ there. Using $\lambda\ge .995$ gives a row bound at most $.90+o(1)$, a contradiction.

**Few composite first factors.** If $r<4n/25$, the composite requests can also be matched while avoiding the entire bank of any one upper long label $x$, as well as one reserved site. Indeed, $x\nmid d$ for all composite labels. Thus
$$
 N_d\ge H_d/2-3,\qquad N_d\ge H_d-H_du_d/x-3.
$$
The second estimate uses $\gcd(d,x)\le u_d$. For $d\le3n$, use $p_d\le\sqrt d$, $u_d\le d/2$, and $\sum_{e\ne d}m'_e\le r-m'_d$ to obtain
$$
 \frac{m'_d}{N_d}+E_d
 \le (2+o(1))\frac{m'_d d}{M}
     +(4+o(1))\frac{(r-m'_d)u_d}{M}
 \le (2+o(1))\frac{r d}{M}<.98
$$
for large $n$. For $d>3n$, one has $H_d/x<\sqrt2/3$ and hence $N_d-m'_d\ge .52u_d$ by (1). Dividing the estimate from (3) by the resulting slack gives
$$
 \frac{E_d}{1-m'_d/N_d}
 \le (4/.52+o(1))\left(\frac r d+\frac r{u_d M^{1/3}}\right)<1.
$$
These bounds also apply with no bank excluded.

## 3. Reserving sites before the matching

Reserve one multiple of a complete source row. In this section we specify the row and which additional positions, if any, to prescribe for composite first factors. The large primes from the $\ell$ rows use no positions at this stage.

If $\ell\ge2k+10$, reserve a row from those $\ell$ rows. Use the small-prescribed-fraction matching with no further prescriptions.

If $\ell<2k+10$ and $r<4n/25$, then $m>.83n$ for large $n$. There is at most one upper label $x$ with $b_x>m-k-2$, by the two-label ordinary bound $b_x+b_y\le m+3$. If it exists, reserve an ordinary row using $x$, taking the row with pair $(x,x)$ if present. Then use the few-composite matching excluding $C_x$. If no such upper label exists, reserve any ordinary row and use the same matching without a bank exclusion.

It remains to prescribe sites when $\ell<2k+10$ and $r\ge4n/25$. Reserve any row having a composite first factor. We seek at least $k+2$ prescribed sites outside each upper bank and each lower long bank with $s_x\ge 2n/5$. For a lower label with $s_x\ge4n/5$, we seek $2k+8$ instead. There are at most two lower labels needing any such prescriptions, and if one needs $2k+8$ then it is the only one.

* For each of these lower labels $x$, designate the required number of composite requests with cofactor $x$ and first factor $d$ not divisible by $x$. Its first factors are distinct and less than $2n$, at most $\ell$ of them are large primes, and only a bounded number are divisible by $x>M/(2n)$. Exclude the reserved complete row. There are at least $2n/5-\ell-O(1)$ eligible requests, more than enough. No composite label is designated more than twice in this step. Assign these requests first, with each chosen multiple outside its corresponding $C_x$.
* Next designate $R_1=\lceil4k+32\log(n+1)+32\rceil$ additional composite requests. Use at most $\lceil j_d/15\rceil$ of each label, where $j_d$ is its number of still undesignated requests. The quotas sum to at least $(r-2k-9)/15>R_1$ for large $n$. These requests have no extra bank exclusion. The total number $R$ of designated requests is at most $.0152n$, and each label has at most $H_d/15+3\le .07H_d$ designated requests.

We show that the designated requests admit simultaneous assignments. Process them in the indicated order, selecting uniformly from the eligible multiples, keeping all sites distinct and avoiding the reserved site. Stop if any accumulated count $h_e$ first exceeds $.05u_e$. Before stopping, the current label $d$ has lost at most $.07H_d+.05u_d+1$ sites, including its own previously assigned requests. Its list before those losses has size at least $H_d/2-2$, even with a prescribed lower bank exclusion, since that bank's label does not divide $d$. Thus there are at least $.37H_d$ candidates at every step before stopping, for large $n$.

For any other label $e$, the conditional probability of adding a site to $h_e$ is at most $(u_e/e+1/H_d)/.37\le 2.8u_e/n$ for large $n$. This uses (3), $u_e\ge\sqrt{L+1}$ and $H_d\ge M^{1/3}$. Set increments to zero after stopping. Take the exponential moment with parameter $1/8$ and use $\exp(1/8)-1\le1/7$. The probability of exceeding $.05u_e$ is at most
$$
 \exp\left(2.8R u_e/(7n)-.05u_e/8\right)\le e^{-.00017u_e}.
$$
Summing over at most $n$ labels gives $o(1)$.

At each of the last $R_1$ steps before stopping, the conditional probability of a site outside any fixed upper bank is at least $.37$. No upper label divides its composite $d$, so the list of exterior sites initially has size at least $H_d/2-2$. The same loss bounds apply and there are at most $H_d+1$ candidates in total. Counting an artificial success after stopping, if $S$ is the resulting number of successes in those steps, then $\mathbb E 2^{-S}\le e^{-.185R_1}$. Hence the probability of fewer than $k+2$ successes is at most $\exp((k+2)\log 2-.185R_1)$. The definition of $R_1$ makes this at most $(n+1)^{-5}$ for large $n$. Summing over at most $n$ upper labels gives $o(1)$. There is therefore an assignment with no stop and all desired exterior sites. Use the small-prescribed-fraction matching on the undesignated composite requests.

## 4. Hall for the remaining long factors

Before placing remaining factors, the blocked sites are the reserved site and the composite first-factor positions. There are at most $r+1$ such sites. The primes larger than $L$ will be supplied later. The following checks verify Hall by the number of distinct long labels represented in a family of requests.

**One label.** If $\ell\ge2k+10$, equation (2) gives at least $L+s_x-r-1=m+s_x+\ell-k-1$ fresh sites, enough for the original $b_x+s_x\le m+1+s_x$ requests.

If $\ell<2k+10$ and $r<4n/25$, a lower label has $q_x\ge\sqrt{2M}-1$, which exceeds $n+r+2$. Its demand is at most $n+1$. Any upper label with $b_x\le m-k-2$ fits by (2). For the possible remaining upper label, the composite positions avoid its bank, and reservation of the complete row leaves its demand at most $q_x-1$. Indeed $b_x+s_x\le q_x$ without a double occurrence, and at most $q_x+1$ with one. We deleted at least one occurrence in the first case and both in the second.

If $\ell<2k+10$ and $r\ge4n/25$, the exterior placements leave at least $m+s_x+1$ free sites for each upper label by (2), and at least as many for each lower label with $s_x\ge2n/5$. For every other lower label, $q_x\ge\sqrt{2M}-1$ still suffices, since its demand plus all blocked sites is at most $m+1+2n/5+r+1\le7n/5+2$.

**Two labels.** For $x<y$ with $x\nmid y$, their least common multiple is at least $2y$. If $y\ge2L/3$, their intersection has size at most $3M/(4L)+1\le3L/4+4$. By (2) the union has at least $5L/4+s_x+s_y-4$ sites. If $y<2L/3$, direct counting gives at least $M/x+M/(2y)-3\ge9L/4-3$. Each lower bound covers the two-label demand plus the blocked sites, since that total is at most $n+s_x+s_y+4$.

Otherwise $y=2x$, since $x>M/(2n)$ and $y\le L$. Then $q_x\ge2L$, $q_y<n$, and $s_y\le k-1$. For $\ell\ge2k+10$, use $q_x\ge L+s_x$ to pay the demand plus $r+1$ blocked sites. For $\ell<2k+10$ and $r<4n/25$, use $s_x+s_y\le \ell+r<n/5$ for large $n$ and $q_x\ge2L$. For the large-$r$ case, $x$ is lower since $x=y/2$. If $s_x<4n/5$, $q_x\ge2L$ suffices since $s_y\le k-1$. If $s_x\ge4n/5$, at least $2k+8$ composite positions lie outside $C_x$. Using $q_x\ge L+s_x$, the shortfall before those exterior positions was counted was at most $2k+3$.

**Three or more labels.** Take three distinct ones $x<y<z$. If none divides another, put $U=M/x$, $V=M/y$ and $W=M/z$. For consecutive pairs the intersection bounds are $U-V+1$ and $V-W+1$, because $\gcd(x,y)\mid y-x$ and $\gcd(y,z)\mid z-y$. For the outer pair use $W/2+1$, because $\operatorname{lcm}(x,z)\ge2z$. Their sum is at most $U-W/2+3$. Bonferroni then gives at least $V+3W/2-6\ge5L/2-6$ sites. If two labels are $x,2x$, the third is incomparable with the smaller. These two incomparable banks alone have a union of size at least $5L/2-3$: the smaller modulus in this pair is at most $L/2$, and the larger one is at most $L$. In either case the union exceeds $2n+1$ for large $n$. The total number of remaining factors plus the blocked sites is at most $(n+m)+(r+1)\le 2n+1$.

Now match all long requests to distinct fresh sites. Assign the short factors greedily. Each has at least $2n$ multiples, while fewer than $2n$ positions have been used. For each deferred prime $p>L$, choose as many distinct multiples as there are remaining requests of that prime, excluding the reserved site if it already paid a request of that same prime. The full interval has enough such multiples by the count in the canonical prefix. These assignments may share sites with the earlier factors, whose primes are all at most $L$ apart from any prime already paid at the reserved site. Each source except the fully reserved row costs at most two positions, and that row costs one. The distinctness and coprimality conditions therefore give divisibility with at most $2n-1$ positions.

The probability estimates prove existence uniformly in the interval shift. The argument uses no enumeration of source sets or intervals. Reflection gives the same result for entirely negative intervals, and a position equal to zero suffices whenever it is available.

## 5. A farther range with few composite first factors

The same argument gives $2n-1$ when $L\ge4n/5+3$ and $r<n/20$, for sufficiently large $n$. In particular it applies in this range when every row either has a prime factor larger than $L$ or is a product of two factors at most $L$.

We may assume $M<n^2$. Use the few-composite matching from Section 2. It works in this range: for $d\le3n$ the row bound there is at most $(2+o(1))rd/M\le .469+o(1)$, while the bound for $d>3n$ decreases with $r$. A lower long label has $q_x\ge\sqrt{2M}-1\ge(4\sqrt2/5)n-1$, which is larger than $n+r+2$ for large $n$. For an upper label, (2) pays its demand if $b_x\le L-r-1$. There is at most one exception, since two would violate $b_x+b_y\le m+3$. If it exists reserve an ordinary row using that label, choosing its double occurrence if present, and exclude its bank from the composite matching. The singleton check is exactly the one in Section 4. If no exception exists, reserve any complete row.

Any pair of incomparable long labels has union at least $3L/2-3>n+r+4$, which suffices for the pair demand plus the blocked sites. A dividing pair must again have ratio two since the long labels are in $(M/(2n),L]$ and $L>4n/5$. Its union has at least $2L$ sites. The three-label union bound from Section 4 still gives $5L/2-6\ge2n+1$. The short factors and deferred primes are handled as before.

## Verification scope

[SubquadraticExact.lean](SubquadraticExact.lean) checks weighted overlap matching, the scalar row margin, a bound used in the exponential-moment calculation, and the arithmetic for exterior assignments. The divisibility and multiple-union estimates used here also have Lean proofs in [QuadraticExact.lean](QuadraticExact.lean). The decomposition, the probabilistic construction and the full interval theorem are proved in the text.
