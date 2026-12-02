# Compatible moments do not fund the entire two-heavy residual

The compatible moments allow the target slack after separate heavy-anchor marginals to tend to zero, even when the explicit source residual in TwoSpareAttachment stays positive.

Choose all heavy primes
\[
 \mathcal Q=(M^{3/8},M^{2/5}]\cap\mathbb P,\qquad w_q=4/5,
\]
and all light primes
\[
 \mathcal L=(M^{1/10},M^{1/9}]\cap\mathbb P,\qquad w_\ell=2/5 .
\]
Every compatible mask contains at most two heavy primes. Every triple consisting of two distinct heavy primes and one light prime is compatible. The compatible cubic residual budget from TwoSpareAttachment tends, after normalization by \(M\), to
\[
 \frac1{10}\log(16/15)^2\log(10/9)>0,
\]
by Mertens and the coefficient \((\min(4/5,4/5)+2/5-1)_+=1/5\).

Put \(r_q=1/q\), \(\lambda=\sum_{\mathcal Q}r_q<1\), and \(\delta=\max r_q\to0\). Construct an abstract target heavy law as follows.

- With probability \(\delta^2\) enter a cluster mode and include each heavy label independently with probability \(r_q/\delta\).
- For each \(q\), assign a singleton atom of mass \(r_q(1-\delta)\).
- Give the unused mass to the empty atom. It is nonnegative since \(1-\delta^2-\lambda(1-\delta)\ge1-\lambda\).

Then the singleton and pair moments are exactly \(r_q\) and \(r_qr_{q'}\). Add independent Bernoulli light bits of parameters \(1/\ell\), independently of the heavy law. All compatible moments, including mixed moments of any feasible order, now have precisely the reciprocal-product values. The canonical arithmetic moment evaluation takes these values up to its usual floor errors.

For \(f(x)=(x-1)_+\), let the actual slack left after paying each heavy marginal at the same light load \(B\) be
\[
 E(B,C)= f(B+\sum_{q\in C}w_q)-f(B)-
              \sum_{q\in C}\big(f(B+w_q)-f(B)\big).
\]
Convexity makes this nonnegative, and the one-Lipschitz bound gives \(E(B,C)\le |C|\). It vanishes for \(|C|=0,1\). Thus in the constructed law its expectation is at most \(\delta^2\sum_q r_q/\delta=\delta\lambda=o(1)\), for any \(B\). This rules out paying the explicit residual using only these slack rows and compatible moments. The construction is a probability law on masks, and whether it can arise from a consecutive-integer interval is unproved.

[PairSlackObstruction.lean](PairSlackObstruction.lean) checks the compatibility inequalities, the scalar residual, the mixture normalization and its moment identities, and the local slack bounds for the empty and singleton heavy states.
