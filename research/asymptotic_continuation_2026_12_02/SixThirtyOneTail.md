# Weighted one-spare comparison and the cutoff 6/31

Let M tend to infinity. Let J=[1,M] and let I be any interval of M consecutive positive integers. Fix any subpower cutoff y=M^o(1). Assign arbitrary prices w_p∈[0,1] to primes p≤y and p>M^(6/31), with all other prices zero. Let X(v)=Σ_{p≤M}w_p v_p(v). Then, uniformly in I and the allowed prices,

  Σ_{v∈J}(X(v)−2)_+ ≤ Σ_{v∈I}(X(v)−1)_+ + o(M).

Thus these weights do not support a fixed positive-density counterexample. In the signed bounded-rank approach the argument improves the outer cutoff from 1/5 to 6/31. A separate [relative prefix-sieve argument](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-gap-removal.md) gives cutoff 50/351 with its prescribed small-profile scale and intermediate-support condition. The present estimate uses a bounded-degree polynomial and allows any subpower small core. Its local cost floor is 6/25.

## 1. The local target polynomial

Work with a quotient scale N→∞, possibly nonintegral. Take any subset of primes p>N^(6/25), at most N, and set x_p=log(p)/log N, r_p=1/p. For a mask B write x(B)=Σ_{p∈B}x_p and W(B)=Σ_{p∈B}w_p. Call B feasible if x(B)≤1. A feasible B has at most four labels. Fix 0≤u≤1. A label is good if w_p>u. Let S be the good labels of cost ≤1/2. Write s=Σ_{p∈S}r_p. Among nongood labels form a graph E with edges p<q when

  x_p+2x_q≤1 and w_p+w_q>u.

Let T be its endpoint set, and e(B) the number of E-edges in B. Every T-cost is below 19/50. For each feasible nongood triple D put

  a_D=e(D)−1_{W(D)>1+u}.

A qualifying triple (W>1+u) has every pair's price greater than u, since the dropped weight is at most one. Its two smallest labels pass the edge cost condition, so a_D≥0. For y_D(B)=1_{D⊆B}, define

  P_E(B)=Σ_{e∈E} y_e(B)−Σ_{D feasible nongood triple}a_D y_D(B).

Then P_E(B)≤1_{e(B)>0} on all, possibly infeasible, target masks. To prove this, restrict E to B. Every two edges sharing an endpoint span a feasible triple: if the labels are a<b<c, the pair of edges contains either (b,c) or (a,c), and its edge cost test suffices for x_a+x_b+x_c≤1. Suppose e(B)>0 and the restricted graph has c edge-containing components. In its line graph, the edges of any one such component are connected. A triple D containing k≥2 edges connects these k line-graph vertices and has coefficient a_D≥k−1. These triple cliques contain every line-graph adjacency. Since adding a clique of k vertices reduces the number of components by at most k−1, the sum of these charges is at least e(B)−c.

Let p be the least endpoint of any edge in B. For each of the other c−1 components pick an edge (r,t) with r<t. The triple {p,r,t} is feasible by x_p≤x_r≤x_t and x_r+2x_t≤1. The two cross pairs involving p pass the edge cost test. As there are no cross edges, their pair prices are ≤u, so the triple has price at most 1+u. This triple contains exactly one edge and therefore has a_D=1. These c−1 triples are distinct and were not already charged as cliques. Thus the total subtraction is at least e(B)−1. If e(B)=0, every a_D evaluated on B is zero. This proves the assertion.

For k=|B∩S| and v=|B∩T| use a single target minorant

  P(B)=k−binom(k,2)+P_E(B)−kv/2.

The first term is at most 1_{k>0}. The second is at most 1_{e(B)>0}. When both indicators equal one, v≥2 and the cross charge is at least one. Otherwise these upper bounds already sum to at most one. Thus P(B)≤1_{k>0 or e(B)>0}≤1_{W(B)>u}. All its monomials are feasible; the S-pairs have cost ≤1, and cross pairs have cost less than 1/2+19/50. Coefficients are absolutely bounded.

## 2. Source polynomial and one budget

Use the following nonnegative sum V of monomials:

1. Feasible good–good pairs.
2. Feasible triples with exactly one good label and W>1+u.
3. Feasible nongood triples with W>1+u.
4. Feasible four-label masks with W>1+u.

Then 1_{W>1+u}≤V on every feasible B. Indeed a qualifying pair has both weights >u. A qualifying triple with at least two good labels is already covered by a pair. The remaining cases are included explicitly. All coefficients are absolutely bounded and the degree is at most four.

For reciprocal expectation write R(y_D)=∏_{p∈D}r_p. The part of V in item 3 combines exactly with −P_E to give

  Σ_{e∈E} r_e (Σ_{p∉e, x_p+x(e)≤1}r_p − 1).

Here and below r_e denotes the reciprocal product. The inner mass is <.775 for large N, uniformly, because its costs lie in (6/25,13/25) and log(13/6)<.775.

The four-label masks in item 4 have all costs below 7/25. If they contain a good label, it lies in S. If all are nongood, a qualifying four-label mask must have a pair of price >u: otherwise splitting it into two disjoint pairs gives W≤2u≤1+u. Each pair in the mask passes the edge cost test because all costs are below 7/25. The reciprocal mass of the band (6/25,7/25) is <.155, since log(7/6)<.155. Consequently item 4 is at most

  s(.155)^3/6 + (Σ_{e∈E}r_e)(.155)^2/2

in reciprocal expectation. The unordered tuple factors 1/6 and 1/2 come from bounding by all ordered tuples, allowing repeats.

For a triple from item 2 with its sole good label of cost >1/2, that label has cost <13/25 and the other two have costs <13/50. These are nongood, and their pair has price >u since the good label is worth at most one. Their pair passes the edge cost test. Such triples cost at most

  (Σ_{e∈E}r_e)·.04,

as log(26/25)<.04 bounds the reciprocal mass of the interval (1/2,13/25). Therefore the above three charges involving E are paid together, using .775+.04+(.155)^2/2<1.

The remaining charges involve S. Two good expensive labels cannot form a feasible pair. Mertens gives an upper bound for item 1 of

  s²/2 + Σ_{p∈S} r_p log(2(1−x_p)) + o(1),

uniformly. In item 2 with sole good label in S, both nongood companions can be cheap: their total contribution is at most s(.735−s)²/2, since all cheap labels together have mass at most log(25/12)+o(1)<.735. Otherwise at most one nongood companion is expensive. In that case its cost lies in (1/2,13/25), and the other nongood cost lies in (6/25,13/50). The respective reciprocal masses are less than .04 and .081 by log(26/25)<.04 and log(13/12)<.081. The combined addition from these expensive companions and the good-label part of item 4 is at most .004s, since .04·.081+(.155)^3/6<.004.

The endpoint set T is cheap, is disjoint from S, and has mass <.46 since log(19/12)<.46. Its mass is also at most .735−s. Thus the reciprocal expectation of the S and cross terms of P is at least

  s−s²/2−s min(.46,.735−s)/2.

Subtract all S-charges from this one budget. With f(x)=log(2(1−x)), the only functional term to bound is Σ_{p∈S} r_p f(x_p).

## 3. Verification of the real scalar reserve

For t∈[6/25,1/2], the cumulative reciprocal mass of points of S at costs ≤t is at most log(t/(6/25))+o(1), uniformly in t by Mertens. Because f decreases, its integral at fixed mass s is maximized by filling with intensity dx/x from 6/25 to (6/25)e^s, with an o(1) error. Precisely, integrate the cumulative masses against −f'(x) on [6/25,1/2]; the cumulative of the filled interval is min(s,log(x/(6/25))). The Mertens error is uniform, and any fill endpoint just above 1/2 caused by that error costs o(1). Hence

  s−Σ_{p∈S} r_p f(x_p)
    ≥ ∫_0^s [1−log(2(1−(6/25)e^t))] dt − o(1).

The series −log(1−(6/25)e^t)=Σ_{j≥1}((6/25)^j/j)e^(jt) converges absolutely for 0≤t≤.735. All coefficients in its Taylor expansion at zero are nonnegative. The constant term of the bracket is ≥.581 because log(38/25)<.419. Its first, second and third derivatives at zero are 6/19, 150/361, and 4650/6859. Therefore the integral is at least

  s[.581+.1578s+.0692s²+.0282s³].

After paying the remaining S charges, the difference is at least s times

  .581+.1578s+.0692s²+.0282s³
   −s−min(.46,.735−s)/2−(.735−s)²/2−.004.

This function has second derivative 2·.0692+6·.0282s−1<0 on each of [0,.275] and [.275,.735]. Exact endpoint values are 6151/80000, 4932711/320000000 and 262552543/40000000000, respectively. All are greater than .006. Thus R(V−P)≤o(1), with uniform error independent of u, the weights, and the chosen label subset. The graph argument is above. All scalar rational constants, the endpoint-based interval reserve, and the support inequalities have Lean checks in SixThirtyOneTail.lean.

## 4. Rooted transfer to the original interval

First replace valuations of external primes by distinct presence. The lost canonical mean load is O(M^(−6/31)) since Σ_{p>M^(6/31)}1/[p(p−1)] has that bound. Dropping repetitions on the target cannot increase its hinge. Let C(v) be the full small-core valuation load.

The core alone satisfies Σ_J(C−2)_+≤Σ_I(C−1)_++o(M): its total linear load on I is at least its total on J by divisor counts, and the bounded core caps at the same threshold have expectations differing by o(1) by the small-profile law. The law assigns independent geometric exponents to primes up to y. Its total-variation error is o(1) uniformly over shifts on any quotient interval of length at least M^ξ, for fixed ξ>0 and y=M^o(1). This is the usual sieve transfer for subpower profiles.

Add the external primes in increasing order. At root q on a q-multiple, let W consist of earlier external primes. The two hinge increments integrate 1_{W>u+1} and 1_{W>u} respectively for z∈(0,w_q), with u=1−C(v)−z. This follows from the one-sided derivative of a hinge; equality at the threshold only occurs at an integration endpoint or isolated point. If u<0, use the common upper and lower polynomial 1, since the target counts every row. Otherwise 0≤u≤1. Put N=M/q and drop any earlier labels p>N (none can occur canonically on a q-multiple, and dropping them lowers the target increment). Since p,q>M^(6/31), the relative cost satisfies
  log(p)/log N > (6/31)/(1−6/31)=6/25.
Use V and P from Sections 1–3 at this quotient scale N and the core-dependent u.

For q>M^(1−η) the omitted source increments cost only O(ηM)+o(M), by Mertens and the bound w_q≤1. The target increments may be discarded there because they are nonnegative. For any fixed η>0, the remaining quotient scales N≥M^η make the lower-scale Mertens errors uniform. After multiplication by the q indicator, all retained monomials have moduli d=q∏_{p∈D}p≤M and degree at most five, with coefficients that are bounded functions of the exact small-core profile. Their coefficients include the integrals over z; this preserves the common bounds.

For d≤M^(1−ξ), transfer such a coefficient on the interval of quotient multiples to the independent-geometric law of the small-core profile. The division by d leaves the core profile unchanged because d consists of external primes. The coefficient's normalized expectation then differs from its model value times 1/d by o_ξ(1)/d+O(1/M). The sum of the reciprocal moduli is bounded, using Σ_{p>M^(6/31)}1/p=O(1) and the degree bound. Every modulus has at most a bounded number of representations in either polynomial and q is its largest prime. Thus the sum of the O(1/M) terms on inner moduli is o(1).

For d>M^(1−ξ), fix the product of primes other than q. The resulting band for q has ratio at most M^ξ, and all q>M^(6/31). Its reciprocal mass is O(ξ)+o(1) uniformly by Mertens. Sum the other primes using their bounded reciprocal mass, and use the simple divisibility bound 1/d+1/M≤2/d. The contribution from boundary terms is O(ξ)+o(1) on both intervals and in the reciprocal model.

Under the common small-core law and for each q and z, the reciprocal source-minus-target difference is at most o_η(1) on the quotient. Sum this error with the factor 1/q; its total is o(1) by the bounded reciprocal mass. Conditional coefficients may depend arbitrarily on the small-core load pointwise because all local estimates are uniform. Finally first let M→∞ and then ξ,η→0. Combining the core and all increment comparisons proves the theorem.

Consequently, by the valuation-cover LP and vertex rounding, demands restricted to primes ≤y or >M^(6/31) have a single product cover of size ≤2n+o(M). In particular, purely by discarding the other prices in a full optimal dual vector, any fixed positive-density gap δ n must have intermediate weighted reciprocal mass

  Σ_{y<p≤M^(6/31)} w_p/(p−1) ≥ δ n/M−o(1).

This restriction does not remove all intermediate prices. Other companion arguments have narrower intermediate-support regimes under additional conditions, and this theorem makes no claim that every arbitrary optimal support lies in its hypotheses.
