# An exact cover above the four-fifths square-root threshold

**Written theorem.** For all sufficiently large n, if L=floor(sqrt(M)) ≥ 4n/5+3, then every n-element source A contained in [2,M] and every interval I of M consecutive positive integers admit a cover using at most 2n−1 positions. The argument combines Hu's and Wang's factor decomposition and weighted matching with the ordinary-factor estimates in the 5 December repository note [Exact covers from 199/200](https://github.com/DenisUkranian/erdos-708-research/blob/5859d385c8574319d8282839f33ea8712f2366d5/research/article_2026_12_04/subquadratic-exact.md). The extension to all composite counts uses a single Hall test, an exterior rank estimate for each long cofactor, and a sharper bound after excluding one upper bank. This note is a written derivation, without a new Lean formalization.

Use the existing theorem for M≥n². Otherwise put T=sqrt(M), k=n−L, and λ=M/n²≥.64. The decomposition in Section 1 of the linked note gives ell rows with first prime >L, m ordinary rows with both factors ≤L, and r=n−m−ell rows with a composite first factor d>L and cofactor ≤L. Each d≤M^(2/3) is minimal above L among the divisors of the source row. Write H_d=M/d, u_d=d/p_d for the largest proper divisor, p_d the least prime divisor and m_d the number of requests using d. Then sqrt(d)≤u_d≤d/2, m_d≤floor(H_d)−u_d+1, and no two distinct composite labels divide each other. In particular their banks intersect in at most M u_d/(de)+1 sites.

A remaining factor x≤L is long when x>M/(2n); write q_x=floor(M/x), s_x for its original demand among the ell+r cofactors, and b_x for its ordinary demand. We use q_x≥L+s_x, b_x≤m+1, b_x+b_y≤m+3 for distinct x,y, b_x+s_x≤q_x+1 (the excess one requires the square row x²), and s_x+s_y≤ell+r. These follow from equations (1)–(2) and the source counting in Section 1 of the linked note. An upper long label satisfies x>T/sqrt(2). Such an x cannot divide a composite first label d: if it did then the source cofactor is ≥u_d≥x, while d≥2x. A lower long label has q_x≥sqrt(2)T−1.

Reserve one multiple of a complete source row, as specified below, deleting the corresponding requests and forbidding its site to subsequent non-prime requests. All unqualified counts b,s,m,r refer to the original source. Let r'∈{r,r−1} be the surviving composite demand. The full set of these requests is denoted R. All estimates tolerate the loss of one site.

**The mixed Hall test.** Let a set X of surviving long requests have demand h and neighborhood C among the available target sites, the union of their multiple banks. Let t_out be the maximum number of distinct requests of R that can be matched into the complement of C. A sufficient and necessary condition, for this X and all subsets of composite requests, is

    |C| + t_out ≥ h + r'.

Indeed, every subset U of R can use at least |U|−(r'−t_out) different exterior sites from a matching of size t_out. Then the joint Hall condition for X and U follows. For necessity take a deficiency-maximizing subset of R (or the elementary maximum matching deficiency formula). It suffices to take all requests carried by any fixed collection of represented labels. In particular different tests may use different exterior matchings. The empty X requires a complete composite matching.

**Complete composite matching.** For each label let N_d be the available number of its multiples and N_de the size of the intersection. Let j_d≤m_d be its remaining requests, j=sum j_d. Define E_d=sum_(e≠d) j_e N_de/(N_d N_e). If j_d/N_d+E_d≤1 for each active d, weighted Cauchy–Schwarz gives Hall: for any request subset with counts h_d≤j_d the function f=sum_d(h_d/N_d)1_{C_d} has sum h=sum h_d and sum of squares ≤h, so its support has size ≥h.

With only the reserved site removed N_d=H_d+O(1) uniformly and N_d−j_d≥u_d−O(1). Substitution of N_de≤M u_d/(de)+1 yields

    E_d/(1−j_d/N_d) ≤ (1+o(1)) ((n−j_d)/d + n/(u_d M^(1/3))).

The last term is o(1) uniformly, since u_d≥sqrt(L+1) and M is comparable to n². Were a row condition to fail along a sequence, d/n=z≤1−a+o(1) for a=j_d/n. Hence d=O(n), p_d≤sqrt(d)=O(sqrt(n)), and p_d/M^(1/3)=o(1). Substituting N_de again and using u_d≤d/2 gives

    j_d/N_d+E_d ≤ z(1+a)/(2λ)+o(1) ≤ 1/(2λ)+o(1)<1.

This contradiction proves complete composite matching.

**Upper exterior lemma.** For every upper x, any t≤.254T composite requests can be matched outside C_x and the reserved site. Here N_d≥H_d/2−O(1), as x does not divide d. If d≤1.95T, then p_d/M^(1/3)=o(1) and

    j_d/N_d+E_d ≤ (2+o(1)) j_d d/M +(4+o(1))(t−j_d)u_d/M
                   ≤ (2+o(1)) t d/M ≤ .9906+o(1).

If d>1.95T, the bank of x costs at most (H_d/x)u_d+O(1) sites and H_d/x<sqrt(2)T/d. Consequently N_d−j_d≥(1−sqrt(2)T/d)u_d−O(1). Cancel N_d in the relative row bound and use N_e≥(1/2−o(1))H_e:

    E_d/(1−j_d/N_d)
      ≤ (2+o(1)) t/(d−sqrt(2)T) + O(t/(u_d M^(1/3)))
      ≤ .508/(1.95−sqrt(2))+o(1)<.95.

The constants are uniform. The same weighted Hall test applies to these restricted lists.

**Cofactor exterior lemma.** For any long x, the composite rank outside C_x and the reserved site is at least s_x−ell−O(1). At least this many distinct composite labels d occur opposite cofactor x after excluding labels divisible by x and the reserved row. Indeed d≤q_x<2n, and the number of multiples of x below 2n is bounded uniformly because x>M/(2n)≥.32n. Each surviving d has at least M/(2d)−O(1)≥.16n−O(1) exterior candidates. Take one representative request of each d. A subfamily of at most .15n labels has enough candidate sites by a single bank. For a larger subfamily the sum of its bank indicators is at least c n². Its second moment is O(n² log n): an off-diagonal intersection is bounded by M gcd(d,e)/(de)+1≤gcd(d,e)+1, and

    sum_(d,e≤2n) gcd(d,e) ≤ sum_(j≤2n) j floor(2n/j)² = O(n² log n).

The diagonal contributes O(n²). Cauchy–Schwarz gives a union of order at least n²/log n, more than all the requests. Hall completes the exterior matching.

**Reservation and one upper label.** If ell≥2k+10, reserve one of the prime rows. For every upper singleton, surviving demand plus r' and the reservation is ≤n−ell+s_x+2, at most q_x.

If ell<2k+10 and r≥k+6, reserve a composite row. Any upper singleton then has exterior rank at least k+2, by the upper exterior lemma and .254T≥.2032n>k+2 for all sufficiently large n. This suffices since its original demand plus r and one site is ≤n−ell+s_x+2 and q_x≥L+s_x.

If ell<2k+10 and r<k+6, m>0. At most one upper x can have b_x>L−r−2, since two would require 2(L−r−2)<m+3≤n−r+3, contradicting r<k+6 and L≥.8n+3 for large n. Reserve an ordinary row using such an exceptional x if there is one, preferring its square x² whenever present; otherwise reserve any ordinary row. All r requests can match outside the exceptional bank by the upper exterior lemma. The row reservation removes one x request or both occurrences of the square, so the residual demand is at most q_x−1. Every other upper singleton has h+r'+1≤q_x directly.

**A lower singleton.** Its excess h+r'+1−q_x is at most s_x−ell+n−sqrt(2)T+3, strictly smaller than s_x−ell−O(1) for large n. Thus the cofactor exterior lemma pays the excess. This argument works for every reservation.

**Two labels.** A dividing pair is necessarily x,2x, since L/(M/(2n))≤2n/T≤5/2. It has full bank of size ≥q_x≥2L, and q_(2x)<n, so s_(2x)≤k−1. The joint excess is at most s_x−ell+n+s_(2x)−2L+4≤s_x−ell+2n−3L+4, and the cofactor exterior lemma again suffices.

For incomparable x<y put U=M/x, V=M/y, D=M/lcm(x,y). If D≤.55n, the union has at least 2L+s_x+s_y−D−1≥1.05n+s_x+s_y−1 positions before removing the reserved site. If D>.55n, V≥2D and U−V≥D, using gcd(x,y)|y−x. The union has at least U+V−D−3≥4D−3>2.2n−3. Either exceeds h+r'+1, which is at most n+s_x+s_y+4 and at most 2n+4.

**Three or more long labels.** Use the three-bank inequality in Section 4 of [the source note](https://github.com/DenisUkranian/erdos-708-research/blob/5859d385c8574319d8282839f33ea8712f2366d5/research/article_2026_12_04/subquadratic-exact.md). For an incomparable triple x<y<z the three pair intersections total at most M/x−M/(2z)+3 (two consecutive difference bounds and the outer half bound). The union has ≥M/y+3M/(2z)−6≥5L/2−6 sites. In a triple with a comparable pair there is a long label w≤L/2 and an incomparable label v≤L. Their union has ≥5L/2−3 sites, since the smaller contributes ≥2L and half the larger contributes ≥L/2. There cannot be three long labels in a divisibility chain. Thus in every case the union before reservation has ≥5L/2−6≥2n+1 sites, enough even with all r' requests, since h+r'+1≤n+m+r+1≤2n+1. This finishes mixed Hall.

The composite and long factors now occupy distinct sites outside the complete-row reservation. Every short factor has at least 2n choices, so these can be assigned greedily. Finally pay the deferred large primes independently, using distinct multiples for repeated requests of any one prime, including a reserved occurrence if applicable. They can share earlier sites because the already credited small factors have all prime divisors ≤L. There are enough multiples of each large prime since the sources are distinct in [2,M]. Counting one full-row position and at most two positions per other source gives the bound 2n−1 and the required divisibility. Negative intervals are handled by reflection and a zero position by taking it.

This result still requires M on the quadratic scale. It gives no unrestricted exact bound in the intermediate range.

## A failure of the distinct-site strategy beyond this result

For an odd prime q and integers s≥2, take M=q^(2s), L=q^s, I=[1,M] and A={2} ∪ {q,2q,...,M}. Put N=M/q, so |A|=N+1 and gcd(A)=1. All N source multiples of q require at least one nondeferred factor divisible by q. A deferred prime exceeds L and cannot be q. Each of the s rows q^(s+1),...,q^(2s) necessarily requires two q-divisible factors, since both factors in an ordinary decomposition are ≤L and a nonordinary least-divisor decomposition of such a row would also have two nontrivial q-power factors whenever used. In fact every listed power is ordinary. At most one duplicate disappears on reserving one complete row. The strategy thus requires ≥N+s−1 distinct q-multiples, and I contains exactly N. Every such factor is long or composite. Taking s=floor(q/(2 log q)) along growing odd primes yields M∼|A|log|A|.

Already for q>h≥2, M=(qh)^2, L=qh, and the same A,I, the h rows j q² for 1≤j≤h are ordinary via q·(jq). Since q²>L every ordinary split of any such row puts q in each factor. This forces ≥N+h−1 distinct q-multiples, with just N available. Taking h=2 yields M=(1/4+o(1))|A|², and h=floor(log q) gives M∼|A|²/(log|A|)². The original covering inequality holds on these examples with B=A. They exhibit the need to allow a target site's prime-power valuation to pay multiple requests, or radically change the decomposition.
