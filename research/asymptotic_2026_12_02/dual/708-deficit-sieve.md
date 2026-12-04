# A finite certificate for bounded total price deficit

Let $0<x_i\le1$ and $1/2\le w_i\le1$, and call masks satisfying $x(B)=\sum_{i\in B}x_i\le1$ admissible. Write $e_i=1-w_i$, $e(B)=\sum_{i\in B}e_i$, $s=\max_i e_i\le1/2$ and $W(B)=\sum_{i\in B}w_i$. Discard zero prices.

**Theorem.** Suppose $e(B)\le 2-s$ on every admissible mask and, additionally, $e(B)\le(3-s)/2$ on admissible triples. There is a polynomial in admissible monomials satisfying
$$
 P(B)\ge\min(W(B),1)\quad\text{on all masks},\qquad
 P(B)\le\min(W(B),2)\quad\text{on admissible masks}.
$$
In particular the single condition $e(B)\le5/4$ on admissible masks suffices. Any prices $w_i\ge\max(1/2,1-5x_i/4)$ are an example. Mask size is unrestricted. Absolute coefficient values grow at most linearly in the degree.

**Expansion.** Order the labels by increasing cost. All terms vanish for the empty mask. Retain labels $i\in B$ independently with probabilities $1-\theta e_i$ and write $z_i=(1-\theta e_i)y_i(B)$. The probability of a nonempty outcome is the sum over labels of $T_{\{i\}}$, where
$$
 T_D=(-1)^{|D|-1}\prod_{i\in D}z_i\prod_{j<\min D}(1-z_j),\qquad
 T_D=(-1)^{|D|-1}\prod_{i\in D}z_i+\sum_{j<\min D}T_{D\cup\{j\}} .
$$
Both identities telescope. Apply the operator $f\mapsto f(0)+f'(0)$. On the original probability it gives exactly $\min(W(B),1)$, since with two or more labels the probability of an empty remainder has a factor $\theta^2$, and with one label it is exactly $\theta e_i$. On an expansion monomial it gives $(-1)^{|D|-1}(1-e(D))y_D$. For $D\subseteq B$ the transformed node $T_D$ without sign $(-1)^{|D|-1}$ takes values $1-e(D)$, $e_k$ and $0$ when $B$ contains zero, one (label $k$), or at least two labels smaller than $\min D$, respectively. When $D\not\subseteq B$ the node vanishes.

**Stopping rules.** Start at singleton nodes and proceed as follows.

1. Stop an even node $D$ if $x(D)+x_{\min D}>1$. If $D$ is admissible, replace its transformed node by $(e(D)-1)_+y_D$. For inadmissible $D$ use zero.
2. Stop an odd node $S$ if there exists $j<\min S$ satisfying $x(S)+x_j>1$ and $e(S)+e_j>1$. Replace its transformed node by $s_Sy_S$, where $s_S=\max_{k<\min S}e_k$.
3. Otherwise expand using the identity above.

Every reached odd node is admissible: it is a singleton or the child of an even node that did not stop, so there is room for any smaller label. For an inadmissible even $D$ its odd parent did not stop, hence $e(D)\le1$. Replacing this nonpositive node by zero majorizes it. At an admissible even node the first replacement majorizes the possible values $e(D)-1,-e_k,0$. At an odd node the second replacement majorizes $1-e(S),e_k,0$ because $1-e(S)<e_j\le s_S$. Thus the resulting polynomial $P$ has the required sign on the entire cube and uses only admissible monomials. Each node has a unique parent, giving the coefficient bound.

**Admissible masks.** When a stopped node $D\subseteq B$ is reached on an admissible mask, $x(D)+x_{\min D}>1$ holds for either parity. All labels $B\setminus D$ must thus be smaller than $\min D$: an omitted label of at least that cost would bring the cost of $B$ above one. Node $D$ is a suffix of the list $B$. Any two suffixes are nested and lie on the same branch. Stopping at an ancestor prevents reaching its descendant, so at most one replacement can affect $B$.

Without replacements $P(B)=\min(W(B),1)$. At an even stop let $h=|B\setminus D|$ be the number of omitted labels. For $h=0$ we get $P(B)=1+(1-e(D))_+$, which is exactly $W(B)$ for $|B|=2$ and at most two for $|B|\ge4$. For $h=1$ we obtain $P(B)=1+e_k+(e(D)-1)_+=\max(1+e_k,e(B))$. If $|B|=3$, then $|D|=2$ and $e(D)\le1$, giving $P(B)\le1+s\le3/2\le W(B)$. For $|B|\ge5$ both quantities in the maximum are at most two. For $h\ge2$ we obtain $P(B)=1+(e(D)-1)_+\le2$ by $e(D)\le2$ and $|B|\ge4$.

At an odd stop $S$ cannot be a singleton by $2s\le1$. For $h=0$ we have $P(B)=e(S)+s_S$. For $|B|=3$ the two required bounds follow from $e(S)+s_S\le2$ and $e(S)+s_S\le3-e(S)=W(S)$. For $|B|\ge5$ we have $e(S)+s_S\le2\le W(S)$. For $h\ge1$ the result is $P(B)\le1+s_S\le3/2$ with $|B|\ge4$ and $W(B)\ge2$. This proves the assertion.
