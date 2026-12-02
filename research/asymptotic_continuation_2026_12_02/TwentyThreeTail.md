# Weighted one-spare comparison with the cutoff 23/123

Let M→∞, J=[1,M], and I be any positive interval of M consecutive integers. Fix any subpower cutoff y=M^o(1). Let w_p∈[0,1] be arbitrary for p≤y and p>M^(23/123), and zero elsewhere. With X(v)=Σ_p w_p v_p(v), uniformly in the weights and shift,

  Σ_J(X−2)_+ ≤ Σ_I(X−1)_+ + o(M).

In the bounded-degree signed polynomial approach this improves the cutoff 6/31 from [the first proof](SixThirtyOneTail.md). The separate relative prefix-sieve cutoff 50/351 uses its own small-profile scale and intermediate-support condition. The present theorem uses an arbitrary subpower small core. It does not establish the full unrestricted asymptotic.

## 1. Target polynomial

Use the quotient setup and edge certificate of [SixThirtyOneTail](SixThirtyOneTail.md), now with relative cost floor a=23/100 instead of 6/25. A feasible mask has at most four labels. Set x_p=log p/log N and r_p=1/p at quotient scale N→∞. For a threshold u∈[0,1], let a label be good if w_p>u, let S be the good labels of cost ≤1/2, and set S_0={p∈S:x_p≤1/3}, S_1=S\S_0. The nongood graph E uses edges p<q exactly when x_p+2x_q≤1 and w_p+w_q>u. Let T be its endpoint set. Retain the polynomial
  P_E=Σ_{e∈E}y_e−Σ_{D feasible nongood triple}(e(D)−1_{W(D)>1+u})y_D.
The pointwise proof that P_E≤1_{e(B)>0} from Section 1 of the cited note applies unchanged, including its component corrections. The cost bound ensuring an edge for each qualifying triple and the existence of the cross component triple do not use the precise floor a.

Write k_S=|S∩B|, k_1=|S_1∩B| and v_T=|T∩B|. Replace the former common cross penalty by the following single polynomial:
  P=k_S−binom(k_S,2)+P_E−Σ_{p∈S_0, e∈E} y_{\{p\}∪e}−k_1 v_T/2.
This is at most 1_{W(B)>u} on every target mask. If both a good singleton and an edge are present, either some S_0 singleton is present and the triple penalty is at least one, or all present good singletons lie in S_1 and the cross pair penalty is at least one. Otherwise the two original upper bounds already sum to at most one. Every edge e has cost ≤2/3 by x_p≤x_q and x_p+2x_q≤1. Thus its triple with S_0 is feasible. The cross pair with S_1 is feasible because every T-cost is below (1−a)/2=.385. All coefficients are absolutely bounded.

## 2. Source polynomial

If a feasible mask has k good labels, then k≤4, and
  binom(k,2)−2binom(k,3)+3binom(k,4)=1_{k≥2}.
This replaces the crude good-pair charge from the first proof. Interpret each binomial as the sum over good feasible subsets of the designated size. Add to it the same three nonnegative polynomials as before: qualifying triples with exactly one good label, qualifying nongood triples, and qualifying quadruples. The resulting V still majorizes 1_{W>1+u} on feasible masks. The identity pays a qualifying pair (where both weights exceed u) and any qualifying triple with at least two good labels.

The E budget uses the cancellation of qualifying nongood triples into the compatible-third mass. It is paid in full even after adjoining qualifying nongood quadruples and triples with the sole good label expensive. Indeed,
  compatible third mass < .854,
  expensive companion mass < .077,
  four-label band mass < .300,
so the total coefficient .854+.077+.300²/2 is less than one. Here the respective exponent bands have reciprocal masses bounded by log(54/23), log(27/25) and log(31/23), using Mertens. Every qualifying nongood quadruple contains an E edge: all its costs are below 1−3a=.31, so every pair passes the edge cost condition, and if both disjoint pairs had price ≤u then W≤2u≤1+u. A triple with the sole good label above cost 1/2 contains an E edge on its two nongood companions, by their costs <.27 and their summed price >u.

For the S budget put s=Σ_S r_p, t=Σ_{S_0}r_p, h=s−t, and v=min(.516,.777−s). Total cheap-label mass is <.777, and T-mass is ≤v by the endpoint band log(77/46)<.516 and disjointness from S. The source good-pair moment is bounded by
  s²/2 + Σ_{p∈S}r_p log(2(1−x_p)) + o(1).
The triple with sole good label in S and both companions cheap costs ≤s(.777−s)²/2. If one nongood companion is expensive, it is in the band (1/2,.54), and the other companion has cost in (a,.27). Their mass product is <.077·.161. Qualifying quadruples with a good label contribute at most s(.300)³/6. Their combined per-s charge is <.017.

The cross target budget costs at most t v²/2+h v/2. The gain from the negative all-good triple term is at least twice the good cheap triple moment, denoted 2T_3. The positive all-good quadruple term is at most min(t,.300)^4/8, since all its costs are <.31, so it has only S_0 labels. Combining everything, for s>0 the good-budget reserve divided by s is at least, up to the original unnormalized uniform o(1),
  [s−Σ_{p∈S}r_p log(2(1−x_p))]/s
  −s −(t v²+h v)/(2s) −(.777−s)²/2−.017+2T_3/s−min(t,.300)^4/(8s).
The case s=0 has no S charge.

## 3. Real estimates and exact grid

Mertens gives t≤.372 and h≤.406 for large N. Within either cost band, each reciprocal mass distribution is bounded by dx/x in its cumulative function up to a uniform o(1). Filling the lowest exponents separately in S_0 and S_1, as in the first proof, bounds s−Σ_S r_p log(2(1−x_p)) below by t A(t)+h B(h)−o(1), where
  A(t)=.568+.1493 t+.0646 t²+.0258 t³,
  B(h)=.7123+h/4+h²/8+h³/16.
These are lower bounds for the averaged integrals of 1−log(2(1−a e^z)) from 0 to t and of 1−log(2(1−(1/3)e^z)) from 0 to h. The Taylor terms of −log(1−c e^z) are nonnegative. The logarithmic constants and derivatives of the first three positive terms are checked in Lean. All uses with s in a denominator can equivalently be read multiplied by s, retaining a uniform additive o(1).

One lower bound is 2T_3≥t³/3−o(1), since every combination of three S_0 labels is feasible. An independent lower bound comes from filling the top of the cost range: among distributions of total mass s and with the reciprocal-density restriction, the mass at high costs is maximized by dx/x on [e^(−s)/2,1/2]. A three-cost sum is feasible when it is ≤1, so pointwise lowering individual costs can only increase the feasible product mass. For precision with the uniform Mertens error ε, discard the most expensive ε of actual mass. The descending quantile at rank t+ε is then at most e^(−t)/2: the actual mass above any cutoff x is no greater than log(1/(2x))+ε. Thus top filling of size s−ε is a valid comparison, and restoring ε in the theoretical top-fill moment costs O(ε). Diagonals where two primes coincide contribute o(1) by Σ r_p²=o(1).

For this lower bound restrict the top-fill law to the 27 cost bins (a_i,b_i] = ((23+i)/100,(24+i)/100], 0≤i<27. Its bin mass is
  min(log(b_i/a_i), max(0,s−log(.5/b_i))).
Use a lower rational approximation L_i for the first logarithm and an upper rational approximation U_i for the second. Put z_i(s)=min(L_i,max(0,s−U_i)). For bin upper endpoints summing to at most one, the corresponding triple is feasible throughout the bins. Therefore the bin sum
  Q(s)= (1/3) Σ_{i,j,k: b_i+b_j+b_k≤1} z_i(s) z_j(s) z_k(s)
is a lower bound for 2T_3 up to o(1), by the six ordered permutations of distinct triples. It is nondecreasing.

The rational logarithm bounds use z=(r−1)/(r+1), 16 terms 2Σ_{k=0}^{15} z^(2k+1)/(2k+1), and tail bound 2z^33/[33(1−z²)] for r≥1. Outward rounding to a grid of 1/100000 is performed after bounding this tail. The only logarithmic constants used for the mass bounds are checked with the same series.

Let r=t/s. In the cell s0≤s≤s1, r0≤r≤r1, put v0=min(.516,.777−s0). A lower bound for the normalized reserve on the feasible part of this cell is
  r0 A(s0 r0)+(1−r1)B(s0(1−r1))−s1
  −[v0+r0(v0²−v0)]/2−(.777−s0)²/2−.017
  +max(s0² r0³/3,Q(s0)/s1)−r1 min(s1 r1,.300)^3/8.
This uses monotonicity of A,B,Q and all powers on nonnegative arguments. The cross expression v+r(v²−v) increases with v and decreases with r on [0,1]², so v0,r0 give an upper bound for that cost. The last term bounds the positive all-good quadruple contribution since min(t,.300)^4/s≤r min(t,.300)^3.

The grid uses s_i=i/400, capped at .777 on the last row, and r_j=j/200. A cell is irrelevant if s0 r0>.372 or s0(1−r1)>.406. For every other cell its displayed lower bound is at least 1/250. This finite check over 311×200 cells is exact rational arithmetic in TwentyThreeTail.lean. It proves R(V−P)≤o(1), with a uniform error in u and the prime labels.

## 4. Rooted transfer

Apply the rooted transfer of Section 4 of SixThirtyOneTail.md, with q,p>M^(23/123). On residual scale N=M/q, any such earlier label p has log p/log N>23/100. The local polynomials V,P have degree at most four, so the transferred moduli qD have degree at most five as before. Full powers, arbitrary subpower core, boundary moduli, and all shifts are handled by the same argument and the same ordering of limits. The claimed inequality follows.

As in the first proof, the bound is equivalent to a single 2n+o(M) product cover for demands restricted to the two outer prime ranges, by LP duality and rounding. Pure deletion of the intermediate prices implies that any fixed positive-density gap δn requires intermediate weighted reciprocal mass at least δ n/M−o(1) in y<p≤M^(23/123).
