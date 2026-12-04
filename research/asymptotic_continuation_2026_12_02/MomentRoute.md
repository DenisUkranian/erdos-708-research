# From one finite certificate to the full asymptotic

**4 December update.** The construction in the external Lean proof by @begcdn supplies the finite certificate below. The original reduction and its arithmetic assumptions are recorded here. [How the missing certificate is proved](../external_asymptotic_2026_12_04/dense-certificate.md).

Fix finite labels P with costs 0<x_p≤1 and prices 0≤w_p≤1. A mask is feasible when its total cost is at most one. Write W(B)=Σ_{p∈B}w_p and y_D(B)=1_{D⊆B}. The missing finite statement is:

> For every such list and every d∈[0,1], a polynomial G with nonempty feasible monomial support satisfies G(B)≤(W(B)−d)_+ on every mask and G(B)≥(W(B)−d−1)_+ on every feasible mask.

No upper bound on the number of labels or the geometry of their feasible faces is assumed here. The coefficient estimate |[y_D]G|≤|D|2^{|D|−1}≤3^{|D|} follows by Möbius inversion, because on subsets E of a feasible D the certificate obeys 0≤G(E)≤|E|. The estimate does not require a separate conjecture.

## Reduction in positive density

Let n≥ρM for a fixed positive ρ and suppose there is a fixed-gap sequence τ(A,I)≥(2+δ)n. Ordinary valuation-cover LP rounding is at most π(M)=o(n). Choose an optimal dual price w from the unit cube. By the [large weighted mass theorem](../asymptotic_2026_12_02/dual/MassThreshold_RU.md), its mean m=Σ_{p≤M}w_p/p is bounded, for instance by 1.263 at sufficiently large M. The argument below only needs an absolute bound m≤C.

Write X(v)=Σ_p w_p v_p(v). Replace each summand by min(1,w_p v_p(v)), giving Z. When X≠Z at a row, Z≥1, so (X−1)_+−(Z−1)_+=X−Z. The removed amount at each prime is a nonnegative linear combination of counts of multiples of prime powers, each available on I at least as often as on A. Consequently Φ_A(Z)≥Φ_A(X).

### 1. Replace very low prices by a single constant

Let 0<b<1. For the capped load L_b from prices w_p≤b, there is a constant μ_b (depending on M and the prices) with

    (1/M) Σ_{v∈K}|L_b(v)−μ_b| = O_C(√b)+o(1),   K=J,I.

Indeed, for p>M^(1/4) its capped contribution has normalized mean at most w_p/(p−1)+1/M. This follows by writing it as a linear combination of divisibility indicators with coefficients summing to at most one. Mertens' theorem bounds the total by O(b)+o(1) on both intervals. For the other primes keep levels p^k≤M^(1/4). The discarded tail at each such prime is bounded in expectation by 1/p^(k+1)+1/M with k the last retained level. Their sum is o(1), by π(M^(1/4))/M^(1/4)=o(1).

Take μ_b to be the mean of the retained low-price load under independent geometric prime valuations with tails p^(−k). Its mean is at most Σ_p w_p/(p−1)≤C+1. For an individual prime the second moment is bounded by w_p²(p+1)/(p−1)²≤3b w_p/(p−1). Independence gives variance O_C(b). Actual interval first and second moments differ from model moments by O(π(M^(1/4))²/M), since the total coefficient weight per prime or ordered prime pair is at most one and each modulus contributes a counting error at most 1/M. In the centered second moment the additional first-moment error is multiplied by the bounded μ_b. Cauchy–Schwarz gives the displayed estimate. Each of the two hinges and the dual objective is stable under this replacement up to O_C(√b)M+o(M), uniformly in the shift.

### 2. Cut degrees before cutting exponent bands

The remaining active primes w_p>b have reciprocal mass at most C/b. For constants c,η>0 to be chosen, put high-price primes ≤M^c into a core S, and retain only one occurrence of each outside prime, giving load W. This last change costs o_c(M) on the source and only decreases the target penalty. Keep the capped contributions on the core. With T=μ_b+S and d=1−min(T,1), the target hinge equals (T−1)_++(W−d)_+. The canonical hinge at two is at most (T−1)_++(W−1−d)_+. In the case T≤1 this is equality. In the case T≥1 it follows by checking whether W≤1 and whether T+W≥2.

The baseline (T−1)_+=T−min(T,1) has target mean at least its source mean up to the bounded-profile error below: its linear term has the required divisibility dominance. Approximate d by a finite mesh, at a total hinge cost at most twice the mesh width times M. Apply the proposed certificate with costs log(p)/log(M) on the external primes, for each mesh value.

First truncate each certificate above degree R. The normalized cost on either interval is at most

    2 Σ_{k>R}(3C/b)^k/k! .

Indeed each compatible modulus D is at most M and so has normalized count at most 2/D. This bound also holds in the reciprocal model, and is independent of c and of the number of prices or labels. On fixed degrees k≤R, a boundary modulus D>M^(1−η) has a largest prime of exponent at least (1−η)/R. Fix its other factors. The possible largest-prime band has log-exponent width at most η, and Mertens gives it reciprocal mass O_R(η)+o_R(1). The sum over the other factors is bounded by the external reciprocal mass to power k−1. Thus the boundary monomials cost O_{b,R}(η)+o_{b,R}(1) in normalized expectation, uniformly in c. Removing these terms loses no asymptotic accuracy as η tends to zero after R is fixed.

For D≤M^(1−η), the quotient interval has length at least M^η. On either quotient interval, core profiles through M^c have total-variation distance at most ε(c/η)+o_{c,η}(1) from independent geometric profiles, with ε(u)→0 as u→0. Here is one derivation. For any individual smooth part h≤H^(1/4) of a quotient of length H, the lower fundamental lemma of the dimension-one sieve, at level H^(1/4), counts its exact profile at least as often as its geometric probability times 1−ε', minus O(H^(−3/4)). The normalized logarithmic sieve parameter is at least η/(4c). The sum of this additive error is O(H^(−1/2)). In the model, the total probability of smooth parts h>H^(1/4) is O(c/η) by Markov on log h and the bound Σ_{p≤M^c}log(p)/(p−1)=O(c log M). Summing the one-sided deficits proves the asserted total-variation estimate. The core may be a subset of these prime coordinates.

Because an external modulus is coprime to the core primes, profiles transfer on its progression. Summing the individual profile and floor errors therefore transfers all retained terms with total normalized discrepancy O_{b,R}(ε(c/η))+o_{b,R,c,η}(1), for a fixed finite mesh. The same profile comparison handles the bounded core term min(T,1) above. Coefficients can be multiplied by the indicators of mesh cells of the exact core profile, with no assumptions on regularity.

### 3. Close the implication

For any desired positive error, first take b sufficiently small and the mesh sufficiently fine. Then choose R large to discard the high degree tail, η small depending on b and R to discard boundary moduli, and c small relative to η for the core law. Finally take M sufficiently large. These choices show that the finite certificate would imply the 2-to-1 hinge comparison with o(M) error for capped dual witnesses after the stated harmless changes. Applying Σ_A Z≤2n+Σ_J(Z−2)_+ gives Φ_A(X)≤2n+o(n), a contradiction to the fixed gap.

The [three-range vanishing-density audit](VanishingDensityAudit.md) covers sequences with n/M→0 separately. With the finite certificate, any fixed-gap sequence would then lead to a contradiction after passing to a subsequence on which n/M converges, regardless of whether its limit is zero. Together with the Erdős–Surányi lower bound this would give g(n)=(2+o(1))n.

The finite certificate is proved in several restricted classes in this directory. The general construction is supplied by the external Lean proof linked above. The local Lean checks verify the baseline decomposition and the source hinge absorption. The analytic moment transfers use the stated standard sieve inputs.
