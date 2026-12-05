# Strict Hall margin for two-choice special requests

The argument below uses the rough quotient estimates and the special ticket graph in Chen Zhisui's Section 3. It gives an exact matching for all requests with two head choices. It also handles mixed requests unless a one-choice group nearly fills its entire canonical head capacity. Further repairs outside this matching are separate. [Pinned manuscript](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex#L99-L178)

Set $F=\log(M/n)$, with $F\to\infty$ in the range treated by Section 3, and let $y$ be its small-prime cutoff. Fix a small-part value $h$ and head $H$. Write $N=M/(hH)$ and $V=\prod_{p\le y}(1-1/p)$. We use $N\ge y^{F^{15}}$. For a set of compatible labels $\mathcal D$ chosen from the extra full powers $c$ of the two-choice tickets, put $S=\sum_{c\in\mathcal D}1/c$. These labels have macro-bases greater than $y$ and satisfy $c\le\sqrt N$. Distinct powers of one base are allowed in $\mathcal D$, but their exact candidate sets are disjoint.

On the positions with exact small part $h$ and exact head $H$, put $X=\sum_{c\in\mathcal D} 1_{\{c\text{ exact}}}$. Equip these positions with uniform probability. Their size before choosing the special color is $(1+O(F^{-3}))VN$. Chen's first and second moment estimates, including his bound for short pair intersections, give
$$
 \mathbb E X=(1+o(1))S,\qquad
 \mathbb E X(X-1)\le(1+o(1))S^2+o(S),
$$
with uniform errors. We show that for some absolute $\varepsilon>0$ and all sufficiently large $F$,
$$
       \Pr(X>0)\ge(1/2+\varepsilon)\min(1,S).
$$

If this failed along a sequence with $F\to\infty$, Cauchy--Schwarz gives
$\Pr(X>0)\ge(1-o(1))S/(1+S)$. Together with the assumed near equality this forces $S\to1$. The reciprocal sum of all allowable full powers in $N^{1/5}<c\le N^{1/2}$ is at most $\log(5/2)+o(1)$ by the reciprocal-prime sum and the negligible higher powers of bases greater than $y$. Thus the low labels $c\le N^{1/5}$ have reciprocal mass at least $1-\log(5/2)-o(1)>0$.

Let $X_0$ count low labels. For any distinct-base $j$-tuple of low labels with $j\le4$, its product is at most $N^{4/5}$. The corresponding quotient length is at least $N^{1/5}\ge y^{F^{15}/5}$. The same fundamental sieve with the additional exactness exclusions at finitely many bases greater than $y$ shows that its normalized overlap probability is $(1+o(1))/\prod_{i=1}^j c_i$, uniformly. In the cubic reciprocal sum the contribution of tuples with repeated base is $o(1)$, since
$$
      \sum_{p>y}\left(\sum_{a\ge1}p^{-a}\right)^2=o(1)
$$
and the total reciprocal mass is bounded. Consequently $\mathbb E[X_0(X_0-1)(X_0-2)]$ is bounded below by a positive absolute constant. Also $\mathbb E X_0^4$ is bounded by expanding the fourth moment, grouping repetitions of labels by the number of distinct bases, and using the same overlap bound. Distinct labels with the same base are incompatible. Hölder's inequality for $X_0^31_{X_0\ge3}$ implies $\Pr(X_0\ge3)$ is bounded below by a positive absolute constant. Applying
$$
     1_{X>0}\ge X-\binom X2+1_{X\ge3}
$$
gives $\Pr(X>0)>1/2+\varepsilon'$ eventually for some fixed $\varepsilon'>0$. This contradicts the near equality and proves the claim.

The loss from the site colors is $O(F^{-2})VNS$ by the single-label capacity bound and concentration in the manuscript, where $S=O(1+\log F)$. Relative to $VN\min(1,S)$ this is $o(1)$. Deleting two reserved sites also changes the relative bound by $o(1)$, since every represented nonempty label set has $S\ge1/\sqrt N$. Once the special color is fixed, every group consisting only of two-choice types has neighborhood at least $(1/2+\varepsilon/2)VN\min(1,S)$. Its full candidate-head occurrence count is at most $(1+o(1))VN\min(1,S)$ as in Chen. Such groups therefore pay at least half of every candidate-head occurrence. Each two-choice request has two different candidate heads. Summing over all $h,H$ proves Hall on any subfamily of two-choice requests.

To include one-choice requests, a group whose subfamily contains a bare label has neighborhood at least $(1-e)VN$, where $e$ can be taken to be an absolute constant times $F^{-2}$. The total number $b+c'$ of one-choice and two-choice occurrences in this group is at most $(1+e)VN$, after increasing the constant in $e$. If the total number of one-choice occurrences in the full fixed $h,H$ group is at most $(1-3e)VN$, then
$$
       b+c'/2=(b+(b+c'))/2\le (1-e)VN.
$$
Consequently if no one-choice group is near saturation in the stated sense, Hall permits exact matching of the entire special family with no dummy requests and up to two reserved sites. The proof uses the exact $h$ pools for the matching. It leaves the small-part ledger and deferred macro overflow in Chen's later steps to be handled independently.
