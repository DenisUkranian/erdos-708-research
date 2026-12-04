# Sharpness of the endpoint exponent \(1+o(1)\)

**Theorem.** For every \(C>1\) and \(0<\rho<1\) there exists \(\varepsilon(C,\rho)>0\) such that for every sufficiently large \(M\) there are a set \(A\subseteq[2,M]\) with \(\max A=M\) and \(|A|=\lfloor\rho M\rfloor\) and an integer \(x\ge0\) satisfying
\[
 x+M\le M^C,\qquad \tau(A,(x,x+M])\ge(1+\varepsilon(C,\rho))|A|.
\]
Thus even at a prescribed density, increasing the right endpoint from \(M^{1+o(1)}\) to any fixed power \(M^C\), \(C>1\), permits a linear excess above \(|A|\).

**Proof.** Put \(J=[1,M]\cap\mathbb Z\). For a finite set of primes \(Q\) write
\[
 W_0(j)=\sum_{q\in Q}v_q(j),\quad Q_*=\prod_{q\in Q}q,\quad
 \chi(j)=\mathbf1_{(j,Q_*)=1},\quad \theta=\prod_{q\in Q}(1-1/q).
\]
The sets \(W_0\ge1\) and \(W_0\ge2\) have respective densities
\[
 d_1=1-\theta,\qquad d_2=1-\theta\Big(1+\sum_{q\in Q}1/q\Big).
\]
Indeed, \(W_0=0\) and \(W_0=1\) are periodic modulo \(Q_*^2\). By the Chinese remainder theorem the event in which \(v_q=1\) and all other valuations vanish has density \(\theta/q\).

Choose \(Q\) so that \(d_2<\rho<d_1\). For this take \(t>0\) with \(1-e^{-t}(1+t)<\rho<1-e^{-t}\), for example \(t\) just above \(-\log(1-\rho)\). Add primes \(q>Y\) until the sum of \(1/q\) first exceeds \(t\). This gives \(\sum_{q\in Q}1/q=t+O(1/Y)\) and \(\log\theta=-t+O_t(1/Y)\). Such primes exist by divergence of the reciprocal-prime sum. Take \(Y\) large once, then fix \(Q\).

Fix \(1<D<\min(C,4/3)\) and \(1/3<\alpha<\beta<D/3\) with \(\lambda=\log(\beta/\alpha)<\rho-d_2\). Let \(\mathcal P\) consist of primes \(M^\alpha<p\le M^\beta\). For large \(M\) this set is disjoint from \(Q\). By Mertens' theorem \(\sum_{p\in\mathcal P}1/p=\lambda+o(1)\). Put
\[
 S(j)=\sum_{p\in\mathcal P}\mathbf1_{p\mid j},\qquad
 W(j)=W_0(j)+\sum_{p\in\mathcal P}v_p(j).
\]
On \(J\) we have \(S\le2\) because \(3\alpha>1\). On each \(I_x=(x,x+M]\cap\mathbb Z\) with \(M^D\le x\le2M^D\), for large \(M\) we have \(S\le3\) because \(4\alpha>D\). On every such interval, including \(J\), replacing \(W\) by \(W_0+S\) changes the sum of \((W-1)_+\) by \(o(M)\). Indeed, the valuations of \(p\in\mathcal P\) are uniformly bounded. Summing the counts for \(p^2\mid j\) over \(p\) gives at most
\[
 M\sum_{p>M^\alpha}p^{-2}+O(M^\beta)=o(M).
\]

There are at least \((d_1+o(1))M\) points \(j\in J\) with \(W(j)\ge1\), and at most \((d_2+\lambda+o(1))M\) with \(W(j)\ge2\), since any added prime must divide \(j\). Choose \(A\) to contain every \(j\) with \(W(j)\ge2\) and add points with \(W(j)=1\) until its size is \(n=\lfloor\rho M\rfloor\). If \(M\) is absent from \(A\), use it to replace a point of weight one. The strict margin guarantees such a point. In both cases
\[
 \sum_{a\in A}W(a)\ge n-1+\sum_{j\in J}(W(j)-1)_+ .
\]

It remains to choose the shift. For \(0\le S\le3\) the following is an identity:
\[
 (W_0+S-1)_+=(W_0-1)_++(1-\chi)S+\chi\binom S2-\chi\binom S3.
\]
For \(W_0>0\) both sides equal \(W_0-1+S\). For \(W_0=0\) check the four possible values of \(S\).

The sums of the first three terms on \(I_x\) and \(J\) differ by \(o(M)\) uniformly in \(x\). For the first, write \((W_0-1)_+=W_0-1+\chi\). For each \(q\in Q\) there are \(O_D(\log M)\) powers \(q^e\) up to \(2M^D+M\). The counts of multiples of each power in two intervals of equal length differ by at most one. For the next two terms expand \(S\) and \(\binom S2\) over primes and pairs. When \((d,Q_*)=1\), the count of multiples of \(d\) coprime to \(Q_*\) in any interval of length \(M\) is \(M\theta/d+O_Q(1)\) by inclusion–exclusion. Sum the error over \(O(M^{2\beta})=o(M)\) pairs and single primes.

For the last term choose an integer \(x\) uniformly from \(\lceil M^D\rceil\) through \(\lfloor2M^D\rfloor\). For each \(1\le i\le M\) and each product \(d=p_1p_2p_3\) of three distinct primes of \(\mathcal P\), the probability of both \(d\mid x+i\) and \(\chi(x+i)=1\) equals \(\theta/d+O_Q(M^{-D})\). Since \(3\beta<D\), the total error over triples is \(o(1)\). Repeated indices in the cube of the reciprocal-prime sum contribute \(o(1)\) by \(\sum_{p\in\mathcal P}p^{-2}=o(1)\). Hence for some \(x\),
\[
 \sum_{j\in I_x}\chi(j)\binom{S(j)}3\ge
 \left(\frac{\theta\lambda^3}{6}-o(1)\right)M .
\]
On \(J\) the corresponding sum vanishes. The identity and estimates give
\[
 \sum_{j\in J}(W(j)-1)_+-\sum_{j\in I_x}(W(j)-1)_+
 \ge \left(\frac{\theta\lambda^3}{6}-o(1)\right)M .
\]

Finally \(W\) is completely additive. For an admissible \(B\subseteq I_x\), product divisibility gives \(\sum_{b\in B}W(b)\ge\sum_{a\in A}W(a)\). Also \(\sum_{b\in B}W(b)\le |B|+\sum_{j\in I_x}(W(j)-1)_+\). Consequently
\[
 |B|\ge n+\left(\frac{\theta\lambda^3}{6}-o(1)\right)M .
\]
For example take \(\varepsilon(C,\rho)=\theta\lambda^3/(12\rho)>0\). Finally, \(x+M\le2M^D+M\le M^C\) for all sufficiently large \(M\). \(\square\)
