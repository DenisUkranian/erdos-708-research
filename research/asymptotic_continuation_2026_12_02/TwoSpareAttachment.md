# Attaching arbitrary prices with two spare prime factors

## Uniform tail lemma

Let \(J_H=[1,H]\cap\mathbb Z\), and let \(I_H\) be an arbitrary positive half-open real interval of length \(H\). Suppose \(0\le z_p\le1\) for \(p\le H\), and \(z_p\le c\) above \(y_H=H^{o(1)}\), where \(c\in(0,1]\) is fixed. Write \(Z(v)=\sum_{p\le H}z_pv_p(v)\). Uniformly in \(t\in\mathbb R\), prices and shifts,
\[
 \#\{a\in J_H:Z(a)>t+2c\}
 \le \#\{b\in I_H:Z(b)>t\}+o(H).
\]

For \(t<0\) every target integer qualifies. Otherwise fix a large integer \(j\) and let \(Y=H^{1/j}\ge y_H\). The number of source rows divisible by \(p^2\) for some \(p>Y\) is \(O(H/Y)\); discard them. On the target retain only first occurrences above \(Y\), which weakens its event.

The \(Y\)-smooth part \(h\) exceeds \(\sqrt H\) on \(O(He^{-j/2})\) source rows. Indeed expand \(h^\eta\) in nonnegative divisor increments at \(\eta=1/\log Y\). Its canonical mean is at most
\[
 \prod_{p\le Y}\frac{1-1/p}{1-p^{-1+\eta}}=O(1),
\]
by \(\sum_{p\le Y}\log(p)/p=O(\log Y)\) and bounded higher-power terms. Apply Markov and discard these source profiles.

For each \(h\le\sqrt H\), exact profile counts are \(Y\)-rough counts at quotient length \(H/h\). The dimension-one fundamental lemma at level \(H^{1/4}\) gives relative error \(O(e^{-c_0j})+o_j(1)\) about \((H/h)\prod_{p\le Y}(1-1/p)\) in both windows. The absolute remainder \(O(H^{1/4})\) is relatively negligible since \(H/h\ge\sqrt H\). Thus any such profile for which the load \(s(h)\) of the core exceeds \(t\) transfers wholesale to target rows, with total error \(O(He^{-c_0j})+o_j(H)\).

For the other counted source rows, delete their two numerically largest positively priced primes above \(Y\). The remaining load still strictly exceeds \(t\), since the deletion loses at most \(2c\). Let \(B\) be the shortest ascending prefix of the remaining present positive-price external primes crossing \(t\) with \(s(h)\) included. It is nonempty. Write \(r=\max B\) and \(d=\prod_{p\in B}p\). Divide by \(d\) and fix the full \(r\)-smooth part \(v\) of the quotient. The remaining quotient \(m\) is \(r\)-rough and composite, since it contains the two spare primes \(>r\). Its canonical length parameter is \(R=H/(dv)\ge r^2\).

For each eligible label \((B,v)\), target rows of the form \(dvm\) with \(r\)-rough \(m\) are certified target crossings. The small core and all positive-price divisibilities up to \(r\) are reproduced. The labels are reconstructible from the target row: the shortest crossing prefix is \(B\), then dividing by \(d\) fixes \(v\). Thus these target resources are disjoint, and also disjoint from all profiles with \(s(h)>t\).

Apply the [shift-uniform rough-composite comparison](https://github.com/DenisUkranian/erdos-708-research/blob/3fd612108a19e49823f31b7241fd3f47232213af/research/uniform_three_2026_11_26/TWO_SPARES.md), from the lower linear sieve and Buchstab's estimate. In a quotient interval of length \(R\) it supplies at least the canonical number of \(r\)-rough composites up to \(R\) minus \(o_j(R/\log r)\). Its hypotheses \(Y\le r\) and \(r^2\le R\le H\) hold. The sum of reciprocals of possible \(v\) is \(O(\log r)\) by Mertens. The sum of reciprocals of possible \(d\) is bounded by \(\prod_{Y<p\le H}(1+1/p)=O_j(1)\). Thus the errors sum to \(o_j(H)\), uniformly in all thresholds. Let \(H\to\infty\) and then \(j\to\infty\).

## Attachment theorem

Take a base load \(B\) for which \(\sum_{a\le M}(B(a)-2)_+\le\sum_{b\in I}(B(b)-1)_++o(M)\), with any fixed nonnegative offset included if desired. Take \(y_M\to\infty\) with \(y_M=M^{o(1)}\). Add prices \(w_q\in[0,1]\) on a disjoint collection \(Q\) of external primes \(q>y_M\) with \(\sum_Q1/q=O(1)\). Order \(Q\) and assume that on each canonical row containing \(q\), the total load of the preceding distinct \(Q\)-primes is at most a fixed \(\gamma<1\). Assume every compatible base prime \(p>y_M\) with \(pq\le M\) has price at most \((1-\gamma)/2\). The full load obeys the same comparison.

Ignore repeated \(Q\)-occurrences at a source cost \(M\sum_{q>y_M}1/(q(q-1))=o(M)\). This only decreases target hinge. Write
\[
 D_T(x,\ell)=(x+\ell-T)_+-(x-T)_+=\int_0^\ell \mathbf1[x>T-z]\,dz .
\]
For fixed \(\ell\ge0\) this increases with \(x\). On each source row telescope its additions in the chosen order. Its contribution from a present \(q\) is at most \(D_{2-\gamma}(B,w_q)\). Target monotonicity gives the simultaneous lower bound \(\sum_{q\mid b}D_1(B(b),w_q)\) on its actual hinge increment. This does not spend one target site twice.

For \(q\le M^{1-\theta}\) with fixed \(\theta>0\), divide multiples by \(q\) to get quotient length \(H=M/q\ge M^\theta\). The base has no \(q\)-price. Base primes \(p>H\) are absent from the source quotient and can be dropped from the target marginal by monotonicity. The retained quotient prices satisfy the tail lemma with \(c=(1-\gamma)/2\), and \(y_M=H^{o(1)}\) uniformly in these \(q\). Under the integral the threshold gap is \(1-\gamma=2c\). The resulting \(o(M/q)\) errors sum to \(o(M)\). Discarding source contributions from \(q>M^{1-\theta}\) costs at most \(M\sum_{q>M^{1-\theta}}1/q=O(\theta M)+o_\theta(M)\). Send \(\theta\to0\) and add the base comparison.

In particular, if \(qq'>M\) for every distinct \(q,q'\in Q\), use \(\gamma=0\). This gives arbitrary prices on \(Q\), prices from \([0,1/2]\) elsewhere outside an arbitrary subpower core, and no exponent separation condition on compatible pairs. The base comparison is the cited two-spare cap inequality together with linear valuation domination. The required mass bound for \(Q\) follows from Mertens because \(Q\) has at most one prime at most \(\sqrt M\). Thus \(Q\) may contain all primes above \(\sqrt M\).

The individual cap hypothesis in the tail lemma can also be replaced by a bound \(2c\) on the combined load of the two numerically largest positively priced external primes on relevant canonical rows, padding by zero when fewer than two are present. That is the precise bound the proof uses.

Lean 4.30.0 verifies the marginal monotonicity, superadditivity, deletion inequality and shifted source threshold in TwoSpareAttachment.lean. The arithmetic sieve, summation and limiting steps have written proofs.

## Cubic heavy primes and the remaining triple charge

One can use an additional heavy prime as one of the two spare factors. Suppose all heavy primes \(Q\) lie above \(M^{1/3}\), and the base load \(B\) has weights in \([0,1/2]\) off the subpower core. The high prices can be chosen arbitrarily in \([0,1]\). For every shift and nonnegative offset included in the base, the full source-minus-target hinge gap is at most
\[
 M\sum_{\substack{\{p,q\}\subset Q,\;\ell\notin Q,\;\ell>y_M\\
                       pq\ell\le M}}
    \frac{\bigl(\min(w_p,w_q)+w_\ell-1\bigr)_+}{pq\ell}
  +o(M).
\]
The sum uses unordered distinct heavy pairs. In particular the comparison holds whenever this sum tends to zero. This allows both heavy primes on a canonical row, with no condition on a light prime that cannot divide a row along with a heavy pair.

Order the heavy primes by increasing weight, and telescope onto the light base. The actual target hinge increment pays \(\sum_{q\mid b}D_1(B(b),w_q)\) by monotonicity. Discard external repeated valuations from the source at \(o(M)\) cost and treat target first occurrences only for heavy primes. Fix a root \(q\), not in the very large tail discarded in the attachment theorem. In its quotient the source has room for at most one earlier heavy prime \(p\), since a canonical row cannot have three primes from \(Q\). Every such \(p>\sqrt{H}\) for \(H=M/q\); every light prime of that source quotient is then \(<p\). To estimate the source increment at \(q\), integrate over \(0<z<w_q\) at target threshold \(t=1-z\) and source threshold \(t+1\).

Use the same fixed-\(j\) running core cutoff in each quotient as in the uniform tail lemma, so the earlier heavy \(p\) is always outside the core. Source rows with core load \(>t\) transfer by their exact core profiles. On the other rows with no earlier heavy, use two light spares as before. With one earlier heavy, use that prime and the numerically largest positive external light prime \(\ell\) as spares. If no such \(\ell\) occurs, the source cannot cross \(t+1\) when its core load is at most \(t\). If \(\ell\) occurs and \(B-w_\ell>t\), the shortest light crossing prefix exists and both omitted factors are larger than its last prime, so the same reconstructible sieve banks work. The target accepts their light-base crossings regardless of its heavy divisors. All these banks are disjoint for fixed \(q,z\).

The residual for a source row with root \(q\), earlier \(p\), and chosen light spare \(\ell\) is confined to
\[
 B+w_p>t+1,\qquad B-w_\ell\le t .
\]
The possible \(t\)-interval has length at most \((w_p+w_\ell-1)_+\). Integrating and summing over possible divisibilities \(pq\ell\) costs at most the displayed triple charge, using \(w_p=\min(w_p,w_q)\). All sieve errors are uniform in the local thresholds and sum over roots because \(\sum_{q\in Q}1/q=O(1)\) by Mertens. The omitted very large roots cost \(O(\theta M)+o_\theta(M)\), then send \(\theta\to0\). The base comparison follows from the two-spare theorem.

## Necessary heavy interactions for general fixed-gap witnesses

Let \(c\in(0,1/2]\), \(\gamma=1-2c\) and \(Q=\{q>y_M:w_q>c\}\), using first occurrences of all external primes on the source and target. Order \(Q\) by increasing weight, let \(B\) contain the other prices, and let \(R_{q,a}\) be the total earlier \(Q\)-load on source row \(a\). The same attachment argument bounds the full hinge gap by
\[
 \sum_{a\le M}\sum_{\substack{q\in Q\\q\mid a}}
     \bigl[D_2(B(a)+R_{q,a},w_q)-D_{2-\gamma}(B(a),w_q)\bigr]_+
   +o(M),
\]
provided \(\sum_{q\in Q}1/q=O(1)\). The light base passes the two-spare comparison since \(c\le1/2\), and the relaxed increment transfer only sees individually affordable base weights. The bracket is zero whenever \(R_{q,a}\le\gamma\). Its positive part is bounded by \(\min(w_q,(R_{q,a}-\gamma)_+)\), since a hinge increment is \(1\)-Lipschitz in its base load and at most \(w_q\).

For \(c=1/2\) a coarser upper bound is
\[
 M\sum_{\substack{\{p,q\}\subset Q\\pq\le M}}
    \frac{\min(w_p,w_q)}{pq}+o(M).
\]
It counts both marks above \(1/2\); pairs with only one high mark are irrelevant to this estimate. For \(c=1/4\), the bracket can be positive only on rows with at least two external prices above \(1/2\) or at least three above \(1/4\). This uses increasing-weight ordering. For a fixed-gap witness, first cap each base and use the established bounded weighted reciprocal mean for nonnegative dual witnesses, so the mass requirement holds for both fixed cutoffs.

## Independent heavy endpoint rounding at an optimal dual

In the ordinary valuation LP, consider an exact optimizer \(w\) and a complementary primal optimum \(u_b\in[0,1]\). Let all heavy primes have \(w_q>1/2\). Change each heavy price independently to \(1/2\) or \(1\), leaving all other prices fixed. Source linear changes equal the sum of target linear changes weighted by \(u_b\), because each heavy prime constraint is tight on the primal.

A row with at least two heavy occurrences, counted with multiplicity, stays above or at hinge threshold one either way. The source-linear change attributed to it cancels the target hinge change because \(u_b=1\) at the old load. A row with no heavy occurrence has no change. On a row with a single heavy occurrence \(q\), write \(L\) for the other load. Rounding \(q\) to one costs exactly \((1-u_b)L\) if \(L+w_q\le1\), and otherwise zero. Rounding it to one half costs exactly \(u_b(1/2-L)\) if \(L+w_q\ge1\) and \(L\le1/2\), and otherwise zero. These conventions include original threshold ties. They follow from the scalar cost
\[
 (L+w'_q-1)_+-(L+w_q-1)_+-u_b(w'_q-w_q)
\]
and are verified by the Lean theorems singleton_raise and singleton_lower.

Sum each endpoint's cost over singleton sites of a given \(q\) and choose the cheaper endpoint separately for that \(q\). The rounded prices obey the known cheap-plus-unit hypothesis off the small core. The sum of the smaller per-prime costs is consequently an upper bound for any fixed-gap dual excess beyond \(2n+o(M)\). For a problematic cubic triple, both \(w_q+w_\ell>1\) and \(w_p+w_\ell>1\). Every corresponding target \(q\ell\) or \(p\ell\) bank consists of active sites, so none of its sites contribute to the raising cost of that anchor. The needed comparison with the actual remaining rounding costs requires additional control of the target singleton profiles.
