# A weighted one-spare comparison above relative cost one quarter

Let N tend to infinity, let C be any set of primes in (N^(1/4),N], let w_p∈[0,1], and let W(B)=Σ_{p∈B}w_p. Put x_p=log p/log N. A mask is feasible when x(B)=Σ_{p∈B}x_p≤1. Every feasible mask has at most three labels. For every u∈[0,1] there are polynomials V_u and P_u with uniformly bounded coefficients, involving only feasible masks of degree ≤3, such that

  1_{W(B)>1+u} ≤ V_u(B) on every feasible B,
  P_u(B) ≤ 1_{W(B)>u} on every B,
  R(V_u−P_u) ≤ o(1),

uniformly over C,w,u. Here R(y_D)=1/∏_{p∈D}p. Thus for J=[1,N] and any positive length-N interval I,

  Pr_J(W>1+u) ≤ Pr_I(W>u)+o(1),

where W uses distinct prime divisors from C. The pointwise polynomials, rather than a standalone error for one interval, permit exact small-core weights and rooted summation.

## Construction on any target mask

A label is good when w_p>u. Let S be the good labels with x_p≤1/2, and write s=Σ_{p∈S}1/p. Call the other label type nongood when w_p≤u. Put a graph E on all nongood labels, using an edge between p<q exactly when x_p+2x_q≤1 and w_p+w_q>u. Its endpoint set T has all x_p<3/8, because x_p>1/4. Write e(B)=|E induced on B|. For a feasible nongood triple D put

  a_D = e(D) - 1_{W(D)>1+u}.

This coefficient is nonnegative. In fact a qualifying triple has all pair weights greater than u (drop a weight at most one), and its pair of two smallest labels satisfies the cost condition.

Define

  P_E(B) = Σ_{e∈E} y_e(B) - Σ_{D feasible nongood triple} a_D y_D(B).

We show P_E(B)≤1_{e(B)>0}. If e=0 on B, all evaluated coefficients a_D are zero. Otherwise consider the connected components of the induced graph that contain an edge. Any two edges sharing a vertex span a feasible triple. In sorted order x_a≤x_b≤x_c, if the two edges include (b,c), use x_b+2x_c≤1. Otherwise the edge (a,c) supplies x_a+2x_c≤1. Both give x_a+x_b+x_c≤1. Within each component, its line graph on the edge-nodes is connected. Each triple with at least two edges connects all its e(D) edge-nodes at cost e(D)−1≤a_D, and these cliques cover all adjacencies. Hence these triple costs have sum at least e−c, where c is the number of edge components. Indeed, start with isolated edge-nodes and add the cliques in any order. A clique with k nodes reduces their number of components by at most k−1, and the final number of components is c.

Choose p to be the smallest endpoint of any edge in the induced graph and fix its component. From each of the other c−1 components choose one edge (r,s') with r<s'. The triple {p,r,s'} is feasible since x_p≤x_r≤x_s' and x_r+2x_s'≤1. Both cross pairs using p pass the cost test, but neither passes the price test since p is in a different component. Thus W({p,r,s'})≤u+1, and the triple has exactly one edge, giving a_D=1. The triples are distinct and were not counted in the line graph charge. The total subtraction is at least e−1, as required.

Let k=|B∩S| and v=|B∩T|. The full pointwise target minorant is

  P(B)= k - binom(k,2) + P_E(B) - kv/2.

The first term is at most 1_{k>0}. The second is at most 1_{e>0}; if both k>0 and e>0 the cross charge is at least 1 since v≥2. Therefore P≤1_{k>0 or e>0}≤1_{W(B)>u}. Its pair moduli in the first term are feasible since S lies below cost 1/2; the cross pair moduli are feasible since 1/2+3/8<1.

## Source majorant and average comparison

Let V be the sum of: all feasible good–good pairs; all feasible triples with exactly one good label; all feasible nongood triples with W>1+u. These are monomials with coefficient one. If a feasible mask has W>1+u, then it has at least two labels. A pair must have both weights >u. A triple with at least two good labels is paid by a pair; the others are included directly. This proves the source pointwise majorant.

Write V_E for the nongood-triple part. The exact reciprocal calculation is

  R(V_E−P_E) =
  Σ_{e∈E} r_e (Σ_{p∉e, x_p+x(e)≤1} r_p − 1),

where r_p=1/p and r_e is a reciprocal product. The inner sum is bounded above by log 2+o(1) because both edge costs are >1/4 and every compatible third cost lies in (1/4,1/2). Thus this part has nonpositive total reciprocal difference for large N.

All source triples have only cheap labels (by their minimum cost strictly above 1/4). Both members of a good pair cannot be expensive. The parts of V outside V_E are bounded in reciprocal expectation above by

  s²/2 + Σ_{p∈S} r_p [ log(2(1−x_p)) + o(1)] + s (7/10−s)²/2.

The middle term is a uniform Mertens bound on expensive partners, whose cost interval is (1/2,1−x_p]. The last term follows from Mertens on all cheap labels, with mass ≤log 2+o(1)<7/10, and from the other two labels in a triple with exactly one good being nongood and cheap. Similarly the expected S and cross terms in P are at least

  s−s²/2−s min(41/100,7/10−s)/2.

Indeed the endpoint set T is disjoint from S, lives among the cheap labels, and has total reciprocal mass at most log 1.5+o(1)<41/100. Therefore the signed difference is bounded by the deficit of these displays. The common neighborhood upper bound admits

  Σ_{p∈S}r_p log(2(1−x_p)) ≤ s−2Σ_{p∈S}r_px_p
  ≤ s−(e^s−1)/2+o(1).

For the last inequality, the cumulative mass of S up to cost t∈[1/4,1/2] is at most log(4t)+o(1), uniformly by Mertens. Integrate residual mass from 1/4 to 1/2. The smallest possible x-weighted mass comes from filling at reciprocal density dx/x from 1/4 to e^s/4, giving (e^s−1)/4 with a uniform o(1) error. Precisely, if the Mertens error is bounded by ε>0, use mass s'=max(s−ε,0)≤log 2, and integrate (s'−log(4t))_+. The loss from replacing s' with s is O(ε).

Finally e^s−1≥s+s²/2+s³/6. After factoring by s, the lower bound for the reciprocal reserve is

  1/2+s/4+s²/12−s−min(41/100,7/10−s)/2−(7/10−s)²/2.

On [0,29/100] this is 1/20−s/20−5s²/12, decreasing and strictly greater than 1/2500 at the right endpoint. On [29/100,7/10] it is −19/200+9s/20−5s²/12, a concave quadratic exceeding 1/2500 at both endpoints. This proves R(V−P)≤o(1). The finite rational reserve and local conditions are checked in QuarterTail.lean.

## Rooted arithmetic application

Let M→∞, J=[1,M], I any positive length-M interval, arbitrary weights on a subpower core of primes up to y=M^o(1), and arbitrary weights on primes >M^(1/5), zero elsewhere. Write X(v) for the full weighted prime valuation load. Then uniformly

  Σ_J(X−2)_+ ≤ Σ_I(X−1)_+ + o(M).

First replace powers of the large primes by presence. This deletes O(M^(4/5)) source weighted valuation in total by the sum of reciprocal squares and only lowers the target hinge. Write C(v) for small-core load. Its base hinge difference satisfies the desired inequality: linear sums of core valuations are ordered by divisibility, and the bounded core caps have matching averages up to o(1) by the uniform small-profile sieve estimate.

Add large primes in increasing size. At a root q on a q-multiple, with previous external load W from p<q and scalar z ranging from 0 to w_q, the hinge increments are integrals of 1_{W>u+1} on the source, and 1_{W>u} on the target, where u=1−C(v)−z. For u<0 one may bound the source by 1 and the target equals 1. For 0≤u≤1 use V_u,P_u with N=M/q and predecessors p≤N. Extra predecessors p>N on target only increase its increment. Since p>M^(1/5) and q>M^(1/5), the relative cost log p/log N is >1/4. The Mertens error for V_u,P_u is uniform when q≤M^(1−η) for fixed η>0, because then N≥M^η. Discard larger q in the source rooted sum at cost O(ηM)+o(M) by Mertens and retain their nonnegative target increments.

Each resulting monomial is qD of degree at most four with qD≤M and coefficient a uniformly bounded function of the small-core profile, obtained by integration across z. For each fixed parameter ξ>0 and qD≤M^(1−ξ), the interval of quotient multiples has length ≥M^ξ−1 and the small-profile law has common independent-geometric comparison with error o_ξ(1) in total variation. Thus the normalized summand has the reciprocal expectation of its coefficient under that common profile law, with error o_ξ(1)/(qD)+O(1/M). The sums of reciprocal moduli are bounded using Σ_{p>M^(1/5)}1/p=O(1); the sum of the rounding errors O(1/M) is o_ξ(1) because each integer qD appears only a bounded number of times. In the boundary M^(1−ξ)<qD≤M, fixing all primes other than q confines q to a multiplicative interval of ratio M^ξ, giving reciprocal mass O(ξ)+o(1) uniformly by Mertens and q>M^(1/5). The boundary errors are O(ξ)+o(1) on both intervals, also for the reference reciprocal expectation. Sum the reference differences O(o_η(1)) against Σ_q1/q=O(1). Take M→∞, then ξ,η→0.

This recovers the existing external exponent 1/5 comparison by a weighted pointwise tail argument in each quotient. It does not bound arbitrary active support below that exponent, and does not establish the full asymptotic.
