# The second term for distinct semiprime sources

Let \(g_{\mathrm{sp}}(n)\) be the supremum of \(\tau(A,I)\) over sets of \(n\) distinct products of two primes, allowing squares. The interval has length \(M=\max A\).

**Theorem.** For all sufficiently large \(n\),
\[
 2n-\sqrt{6n}-O(1)\ \le\ g_{\mathrm{sp}}(n)\ \le\ 2n-\sqrt{6n}+18 .
\]
The absolute constants are uniform in the primes and the shift. This is an independent derivation of the second term. An [earlier project report, Section 5](https://github.com/redlydi/Erdos708-Research/blob/main/reports/REPORT.md) already records the exact result for class \(G_2\). No priority claim is made for the numerical asymptotic.

## Upper bound

Take a positive interval, reflecting a negative one or choosing zero when available. The full interval contains at least the valuation of each prime in \(\prod A\), since every prime power \(p^j\) has at least \(\lfloor M/p^j\rfloor\) multiples. A missing valuation unit after a partial cover can therefore be supplied by one more position.

Represent each \(pq\in A\) by an edge between the labels \(p,q\), using loops for squares. There is at most one edge per unordered pair and at most one loop per label. For each edge choose a multiple of \(pq\) in the interval. Group edges that chose the same position, let \(v_i\) denote the number of labels in group \(i\), and put
\[
 S=\sum_i(v_i-1).
\]
At that position count one valuation unit per incident label and one extra for each loop in the group. The position provides all these units and the credit never exceeds the group's demand. With \(h\) loops this saves \(S+h\) positions relative to paying individually for the \(2n\) demand units. Let \(r_p\) denote the residual demand for \(p\). If \(r_p>0\), unused valuation at selected positions can still be counted.

Call a prime \(p\le\sqrt M\) small. Let \(\mathcal T\) contain all primes having a loop and all loopless small primes with \(r_p\ge2\). Write \(T=|\mathcal T|\). For each included loopless prime select a multiple of \(p^2\). If already chosen we had credited at most one valuation unit for this prime there, so one extra is free. A fresh position supplies two remaining units and again saves a position. Coincidences between newly chosen positions for distinct primes can only improve the saving. Pay the remaining demand unit by unit. Then
\[
 \tau(A,I)\le2n-S-T. \tag{1}
\]

Bound \(u=S+T\) from below. In each group a small prime outside \(\mathcal T\) has at most two incident nonloop edges, since otherwise at least two units would remain uncredited there. Across all groups at most \(2\sum_{i:v_i\ge2}v_i\le4S\) edges touch small primes outside \(\mathcal T\). There are at most \(T\) loops. Every remaining edge meets \(\mathcal T\) because two primes above \(\sqrt M\) would have product above \(M\).

In a group on \(v\) vertices, the number of nonloop edges meeting at least one of the \(T\) designated labels is at most
\[
 f(v,T)=\begin{cases}v^2/2,&v\le T,\\Tv-T^2/2,&v\ge T.\end{cases}
\]
For \(v\ge T\) the exact combinatorial maximum is \(\binom v2-\binom{v-T}2\), and for \(v\le T\) it is at most \(\binom v2\). The function \(x\mapsto f(x,T)\) is nonnegative, convex and zero at zero, so \(\sum f(x_i,T)\le f(\sum x_i,T)\) for \(x_i\ge0\). Its derivative is \(\min(x,T)\), giving \(f(v,T)\le f(v-1,T)+v\). Only groups with \(v_i\ge2\) need be counted. Hence
\[
 n\le 4S+T+2S+ f(S,T)\le6u+f(S,T).
\]
If \(S\le T\) then \(f(S,T)=S^2/2\le u^2/8\). If \(S\ge T\),
\[
 f(S,T)=uT-\tfrac32T^2\le u^2/6.
\]
Thus \(n\le 6u+u^2/6\) and hence \(u\ge\sqrt{6n+324}-18\). Substitution in (1) proves the upper bound.

## Lower construction up to an absolute constant

Set \(l=\lceil(1+\sqrt{1+24n})/6\rceil\), so \(l\) is the least integer with \(\binom l2+l^2\ge n\). Choose \(l\) distinct primes from \([X,1.01X]\) and \(l\) distinct primes from \([1.10X,1.11X]\). The prime number theorem guarantees these for large \(X\). Form \(A\) from any \(n\) distinct pairwise products of two distinct first-group primes or one from each group, including a cross-group product. Then \(M\le1.1211X^2\) and all \(2n\) demanded valuation units come from the selected primes.

Choose a large positive \(Q\) by the Chinese remainder theorem such that
\[
 Q\equiv p^2\pmod{p^3}\quad(p\text{ in the first group}),\qquad
 Q\equiv p\lfloor p/2\rfloor\pmod{p^2}\quad(p\text{ in the second group}).
\]
Take the interval of \(M\) integers centered at \(Q\), namely \(I=\{Q-\lfloor (M-1)/2\rfloor,\ldots,Q+\lfloor M/2\rfloor\}\). The center supplies exactly \(3l\) valuation units. If for \(0<|j|\le M/2\), \(Q+j\) had two different selected prime divisors, their product would divide \(j\) even though it is at least \(X^2>M/2\). A nonzero offset cannot be divisible by the square of a first-group prime, by the same reasoning using \(p^2\mid Q\). For each second-group prime, the distance from \(Q\) to the nearest multiple of \(p^2\) equals \((p^2-p)/2>M/2\) for large \(X\) since \(p\ge1.10X\). Thus an off-center position supplies at most one selected valuation unit.

A cover of size \(b\) supplies at most \(3l+b-1\) units. Therefore \(b\ge 2n-3l+1\). Since \(3l\le(1+\sqrt{1+24n})/2+3=\sqrt{6n}+O(1)\) the lower bound follows. All constructed sources are squarefree semiprimes.
