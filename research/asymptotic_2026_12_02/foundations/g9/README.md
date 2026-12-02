# No normalized two-high-prime obstruction for nine sources

**Theorem.** If a nine-source counterexample to the bound 12 exists, choose one minimizing its maximum M and then maximizing the sum of the sources. Its set of prime divisors at least 13 cannot consist of exactly two primes p,q both larger than the square root of M. This removes an entire branch in the previous g(9) reduction. The cases with one such prime, or with a prime at least 13 whose square is at most M, require separate arguments.

The result uses the smaller bounds g(4)≤5, g(5)≤6, g(7)≤9 and g(8)≤11 and the earlier frontier reduction. The normalized statement matters because replacing a source by a multiple can change its prime divisors. The numerical counts below count pairs of cofactor groups, which can represent more than one set or interval.

## Previous reduction used

The earlier high–high reduction at commit ba57dc6cbd75a8bae687a4ba697a2a3554574a5d in DenisUkranian/erdos-708-research is included as [PRIOR_FRONTIER.md](PRIOR_FRONTIER.md). It proves support ≥4 for each prime, excludes M≥24010 and constructs a finite overestimate of both cofactor groups using upward closure, pair deletion, triple compression and three additional slots. Its numerical frontier consisted of 26,044,729 pairs. The replay here regenerates that frontier from the earlier generator and applies the following additional tests. The previous write-up proves the inherited pruning rules. Nothing requires treating a previously surviving pair as realizable.

Write the two source groups as p times a set of cofactors and q times a set of cofactors, with products of those cofactors U and V, respectively. Put D=UV and H=gcd(U,V). The two supports have sizes (4,5) in either order, or (4,4) with a ninth smooth source s. All cofactors and s are 11-smooth. No cofactor equals 1 in a normalized obstruction since a prime source can be appended in one slot. In particular M≥65 since a support of four has largest cofactor at least 5.

## Comparing two covers at a shared point

For the p group, take the quotients of all p-multiples in I. They form a consecutive interval of length at least floor(M/p), at least the largest cofactor. Apply the appropriate g(4) or g(5) bound in this quotient interval. Pad if necessary to at least four or five distinct points to pay the required power of p. Lift to obtain a set X of at most five or six multiples of p. Construct Y similarly for q. If 0 lies in I, the one-point cover {0} suffices. An all-negative interval can be reflected.

As pq>M, X and Y meet in at most one position. In the disjoint case their union suffices for nine high sources. In the eight-high case its size is at most ten, and we can pay s with two additional positions as shown below. If they meet at b, their union has size at most ten or nine respectively. The high-prime demands are paid independently by X and Y. Let h be the missing part of D after using X union Y, i.e. D/gcd(D,product(X union Y)). Then h divides gcd(H,b). Indeed, prime by prime, if the two small demands have exponents u and v, the union contains at least max(u,v) and at least u+v−v_l(b). Consequently the deficit is at most min(u,v,v_l(b)).

Call an integer N packable with capacities (c1,...,ck) if its prime factors can be assigned to k possibly empty bins whose products are at most the capacities. This property passes to divisors. Capacities floor(M/j),...,floor(M/(j+k−1)) suffice whenever at most j−1 previously chosen small-cover points have to be avoided. Small-cover points may overlap high-prime carriers when their demands are coprime.

**Neighbour repair.** If h divides b and h has a factorization x*y with x,y≤M/2, such that x and y are different or x=y≤M/3, then two points outside X union Y suffice for h. Both x and y are coprime to pq. On the longer side of b there is room for every displacement of size ≤floor(M/2). For unequal nonunit factors use offsets of those sizes, with the same sign. Their offsets are divisible by neither p nor q. For equal factors x, there are at least three consecutive multiples of x in I including b. At least two others are within two steps of b; p,q≥13 do not divide their nonzero offsets. Unit factors can be omitted. The criterion passes to divisors: if reduced factors become equal to t>M/3 the original factors must both have been t, since neither is larger than M/2.

**Sparse carriers.** For a small factor t coprime to pq, any j≤5 consecutive multiples of t include at most one p-multiple and one q-multiple. Hence three small factors of capacities floor(M/3), floor(M/4), floor(M/5) can always be appended successively outside both carrier sets. For the smooth source alone two factors ≤M/5 suffice even after one extra repaired neighbour has been used. Such a split of every 11-smooth s≤M exists for M≥65: if s≥5, take a divisibility-minimal divisor ≥5. It is one of 5,6,7,8,9,11 (a prime ≥5, or a minimal product of 2 and 3), and the complementary factor is ≤M/5. If s<5 it fits by itself.

## Nine high sources

If H satisfies the neighbour criterion, so does every possible h. This closes 15,547,875 of the 15,633,604 remaining pairs in this branch. Otherwise consider the divisibility-minimal divisors t of H failing that criterion. Any failing h is a multiple of such a t. Hence t divides b. Choose four p-carriers and five q-carriers (or vice versa), both sets including b, at a cost of at most eight. This time the carriers are needed only for their high primes, and b also provides t. If D/t packs into four bins with capacities floor(M/2),...,floor(M/5), choose their multiples successively, avoiding b and each previous small point. Their union with the carriers costs at most twelve and supplies the whole product. For each of the last 85,729 pairs the finite verifier finds such a packing for every minimal failing t.

## Eight high sources and one smooth source

When X and Y meet, if h≤M/2, one neighbour of b supplies h. The two-slot smooth-source split above finishes within twelve. The same split handles disjoint X,Y, using at most twelve. Otherwise h divides H and h>M/2. Let t be a minimal divisor of H greater than M/2 with t dividing h. Start afresh with four p-carriers and four q-carriers, both including b, of union size seven. There are five slots available for small factors in addition to b.

If a multiple w of s distinct from b exists, choose w and use four slots for D/t with capacities floor(M/3),...,floor(M/6) avoiding b,w and prior small points. If b is the only multiple of s in I, it is divisible by lcm(s,t). Five other small points for D/(t/gcd(t,s)) suffice, with capacities floor(M/2),...,floor(M/6). A five-bin packing of D suffices simultaneously for every s in this latter alternative. Together with the small-h case, these tests leave 13 pairs of groups, at M=285,288.

For the last pairs enumerate the possible smooth sources f=s, 2≤f≤M. When M itself is smooth we must have f=M. Apply the earlier necessary source threshold and pair-deletion rules, then check every divisor k of H with 2k>M, including the actual h. Any one of these independent certificates suffices:

1. Pack kf into three bins of capacities floor(M/3),...,floor(M/5) outside X union Y. This pays the actual missing demand if k=h.
2. With the new seven high carriers at b, pack Df/k into five bins avoiding b. The common carrier supplies k.
3. Pack D/k into four bins avoiding b,w as above. For floor(M/f)≥2 such a w always exists. For the remaining f, also verify the five-bin case D/(k/gcd(k,f)) for w=b.

Every required case has a valid certificate. These alternatives use only divisibility, counts of guaranteed multiples and interval length. No shift was sampled.

## Replay

Run python3 replay.py with a C++17 compiler. The C++ source integrates the existing finite generator and the new arithmetic filters, using integer factorization and bin capacities. Every positive greedy answer constructs a packing. Some final cases also use exhaustive assignment of individual prime factors to slots. A failed greedy test only passes the case to the next test. The replay checks both pre-existing and new cardinalities, empty residual output, and successful exit.

The formal external input for this result is the indicated smaller-source bounds. The reduction, the new shared-point argument, and the finite verifier are supplied so that they can be audited separately. No equality for g(9) or asymptotic estimate for all n follows from this branch alone.
