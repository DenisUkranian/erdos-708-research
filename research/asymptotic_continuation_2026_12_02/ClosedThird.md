# Exact rounding at the closed one-third boundary

Let w be an optimal ordinary valuation-cover dual vector in [0,1], and suppose all its positive prices are at least 1/3. Then an optimal vector v uses only
  {0,1/3,1/2,2/3,1}.
It is obtained by fixing 0, 1/3, 2/3 and 1, replacing prices in (1/3,2/3) by 1/2, and replacing those in (2/3,1) by 1.

In fact, fix a complementary primal optimum z_b∈[0,1]. For any new vector v with positive support in the original support, the exact loss is
  Φ(w)−Φ(v) = Σ_b [(X_v(b)−1)_+−z_b(X_v(b)−1)].
Indeed, the primal slack at every positive coordinate of w is zero. Also z_b=0 when X_w(b)<1 and z_b=1 when X_w(b)>1. To get zero loss it suffices that for every target row
  X_w<1 implies X_v≤1,
  X_w>1 implies X_v≥1,
  X_w=1 implies X_v=1.

Check by the number of positive occurrences, counting multiplicities. For at least four occurrences both loads exceed one. For three occurrences both loads are at least one, and equality at the original load requires all three prices exactly 1/3, which are fixed. For two occurrences, if both prices are moved moderate, the new sum is one. A price above 2/3 paired with any other strictly positive one gives a sum above one before and after. A fixed 1/3 paired with a moved moderate gives both sums below one, and fixed 2/3 paired with a moved moderate gives both sums above one. Pairs of fixed prices do not change. Singles satisfy the claimed implications because the only move to one starts from below one; the empty row is trivial. The full row lemma for arbitrary finite multiplicity and the exact zero-loss conclusion are formally proved in ClosedThird.lean over the rationals. The direct proof works over the reals.

## The only remaining edge of this rounding

Let H now denote the primes of exact price 2/3 in v. For a given p∈H, let T_p be the target rows which have exactly one occurrence of p and exactly one price-1/3 occurrence, and no other positive occurrences. Replace every p∈H independently by either 1/2 or 1, leaving other prices fixed. On any row with two H occurrences, both original and new loads are at least one, and z_b=1. On a row with one H occurrence the sole nonzero loss comes from T_p. Indeed the remaining price is zero, 1/3, or at least 1/2: zero gives no overshoot above one, exact 1/3 gives the old tie, and at least 1/2 keeps both old and new at or above one. Then the exact costs for this anchor are
  D_p^-=(1/6)Σ_{b∈T_p} z_b,
  D_p^+=(1/3)Σ_{b∈T_p}(1-z_b).
Hence min(D_p^-,D_p^+)≤|T_p|/9, and a simultaneous choice of endpoints realizes the sum of the smaller losses. The labels in the original small core may be kept fixed if desired. The resulting vector has only prices ≤1/2 or 1 outside the retained core, so the existing mixed-price comparison applies.

Thus a fixed positive-density violation at the closed price floor 1/3 would require at least 9δn−o(n) exact two-occurrence target ties between prices 1/3 and 2/3 with the two-thirds anchor off the core whenever the gap is δn. Moreover rounding 2/3 down costs at most (1/6)∑_A ∑_{p∈H}v_p(a), so a fixed gap also forces M∑_{p∈H,,p>y}1/(p−1)≥6δn−o(n) if the core stops at y=M^o(1). Without these ties, or with negligible reciprocal mass of the exact two-thirds prices, the argument proves coefficient two under the closed one-third price floor. It does not show that these price classes cannot occur.
