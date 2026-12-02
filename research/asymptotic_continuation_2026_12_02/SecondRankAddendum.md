# A partially admissible highest rank

Let \(R\ge12\) and suppose all label masks of cardinality at most \(R-1\) are admissible, an arbitrary portion of those of cardinality \(R\) is admissible, and no higher mask is admissible. For arbitrary \(w_i\in[0,1]\), put \(W(B)=\sum_{i\in B}w_i\) and \(f(B)=(W(B)-1)_+\). There exists a polynomial of degree at most \(R-1\) that is bounded above by \(f\) on all masks and bounded below by \((W(B)-2)_+\) on every mask of cardinality at most \(R\). Thus the comparison needs no moments of rank \(R\), even if that rank contains admissible masks.

## Positive second increments

For \(S\ne\varnothing\) of size \(s\ge2\), let
\[
 c_2(S)=\frac{1}{s(s-1)}
 \sum_{\substack{i,j\in S\\i\ne j}}
 \bigl[f(S)-f(S\setminus\{i\})-f(S\setminus\{j\})
                       +f(S\setminus\{i,j\})\bigr].
\]
Each bracket is nonnegative because \(f\) is the hinge of an additive load. It is at most \(\min(w_i,w_j)\) by monotonicity and the one-Lipschitz bound of the hinge. For a fixed mask \(B\) of size \(N\), let \(F_j\) denote the average of \(f\) over \(j\)-subsets of \(B\). Then the average \(C_s(B)\) of \(c_2\) over its \(s\)-subsets equals \(F_s-2F_{s-1}+F_{s-2}\), by the uniform distributions after deleting one or two members. Since \(F_0=F_1=0\),
\[
 f(B)=\sum_{s=2}^N (N-s+1)C_s(B)
     =\sum_{\substack{S\subseteq B\\s=|S|\ge2}}
         c_2(S)\frac{s}{\binom{N}{s-1}}.
\]
Also \(C_s(B)\le W(B)/N\) because the mean of \((w_i+w_j)/2\) for the uniform ordered pair is \(W(B)/N\).

## Removing the top degree

For \(2\le s\le R\), replace \(1/\binom{t}{s-1}\) by its interpolant on nodes \(s+1,\ldots,R\) if \(R-s\) is even, and on \(s+2,\ldots,R\) if \(R-s\) is odd. Empty lists mean the zero polynomial. The number of nodes is even, and the reciprocal is completely monotone on \(t\ge s\). The same paired-node remainder argument as in RankPermutationHinge.md makes each replacement smaller than the reciprocal on all integer \(t\ge s\). The polynomial
\[
 G(B)=\sum_{\substack{S\subseteq B\\2\le |S|\le R}}
                 |S|\,c_2(S)\,\psi_{|S|}(|B|)
\]
therefore lies below \(f\) everywhere. Its monomial factors are \(y_S\) times a polynomial of degree at most \(R-s-1\), except for the zero term at \(s=R\). Its multilinearization has degree at most \(R-1\).

For \(N\le R\) only terms at prefix ranks \(s=N,N-1\) can lose. The relative loss at \(s=N\) is
\[
 a_N=
 \begin{cases}
 N(N-1)/(R(R-1)),& R-N\text{ even},\\
 N(N-1)(3R-2N-2)/(R(R-1)(R-2)),&R-N\text{ odd}.
 \end{cases}
\]
At \(s=N-1\) it is zero unless \(R-N\) is even, and then it is \(b_N=N(N-1)(N-2)/(R(R-1)(R-2))\). When \(N=2\) the previous-rank term is absent.

For these formulas, use the beta representation from RankPermutationHinge.md with order \(s-1\), now on \(t=s,s+1\). The finite difference of even order \(d\) at \(t=s\) has magnitude \((s-1)/((s-1+d)(s+d))\); at \(t=s+1\) it has magnitude \(2(s-1)/((s-1+d)(s+d)(s+d+1))\). These give the single-omission coefficient and the later one of the two omitted nodes. At \(t=s\) with two omitted nodes, use the Newton remainder from SplitRankAddendum.md, integrating \((1-u)^d(1+du)\) against \((s-1)u(1-u)^{s-2}du\), where \(d=R-s-1\). Divide by \(1/\binom{s}{s-1}=1/s\) to obtain the odd formula.

All omitted-node interpolants are nonnegative, even at the omitted nodes, by their Newton formula evaluated to the left of the first node. Thus all relative losses belong to \([0,1]\) and \(G\) is nonnegative on \(N\le R\). When parity is even, \(a_N\le N/R\) and \(b_N\le N/R\). When parity is odd, \(a_N\le3N/R\) since \(N\ge2\). With the second-rank multiplier \(2\) for \(s=N-1\), this gives
\[
 f(B)-G(B)\le (a_N+2b_N)\frac{W(B)}{N}\le 3W(B)/R .
\]
For \(W(B)\ge4\), both potentially lost second increments vanish, since deleting up to three labels leaves load at least one and the hinge is linear there. For \(W(B)<4\), the loss is at most one by \(R\ge12\). In either case \(G(B)\ge (W(B)-2)_+\).

As before, Möbius inversion bounds all coefficients by \(3^{|D|}\). The interval transfer therefore applies directly to arbitrary active weights on two adjacent rank strips \(M^{1/(R+1)}<p\le M^{1/(R-1)}\), \(R\ge12\). Prime-power corrections on the canonical interval and the valuation LP rounding are handled as in RankPermutationHinge.md. The construction does not permit an arbitrary spread of costs below the top rank.

The exact rational replay is second_rank_replay.py. The Lean file checks the local second-increment inequalities and the polynomial numerator bounds. The interpolation and interval transfer are the written arguments above.
