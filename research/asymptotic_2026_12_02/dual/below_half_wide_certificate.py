#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial

from rooted_mixed_certificate import complement, denominator

eta, sigma = Q(1,513), Q(43,100)
a, k = Q(1,2)-eta, Q(281,250)
L, t = Q(127,50), Q(1263,1000)
r = 1/(Q(3,2)-3*eta)
a4 = k*k/(2*(1-2*sigma/3))
a3 = k*(1/(1-2*sigma/3)+1/(1-k/2))

def reserve(s):
    return s**3/6-s**4/12-s**5/120

def exponential_degree_12_upper(x):
    return sum(x**j/factorial(j) for j in range(13)) + (
        x**13/factorial(13))/(1-x/14)

checks = {
    'large-mass gap': t-(1-Q(3,250))*t*t/6-1-Q(1,4000),
    'exp upper gap': Q(71,20)-exponential_degree_12_upper(t),
    'log-2 bound': sum(Q(347,500)**j/factorial(j) for j in range(6))-2,
    'low-mass base gap': Q(1,2)-3*eta-(Q(1,2)+eta)*a4-4*eta*a3,
    'Bonferroni root gap': (1-Q(19,20)-Q(19,20)**3/24)/3-(r-Q(2,3)),
    'Selberg root gap': Q(7,2000)-(r-Q(2,3))*k,
    'strict-profile clipping gap': reserve(sigma)/2-eta*L,
    'intermediate-cost rooted margin': (reserve(Q(3,5))-(L-Q(13,10))/160)/2
        - reserve(sigma)/2,
    'high-cost rooted margin': (reserve(Q(4,5))-(L-Q(3,2))/56)/2
        - reserve(sigma)/2,
    'support upper gap': L-t/a,
    'normalized mass gap': Q(1267945,10**6)-t/(1-2*eta),
    'sqrt(3) comparison gap': (3-Q(1267945,10**6))**2-3,
}
for description, gap in checks.items():
    assert gap > 0, (description, gap)
    print(description, gap)

early_step = Q(1,2000)
early_margin = min(
    complement(l+early_step,l+early_step)-1/denominator(l)
    for l in (Q(19,20)+i*early_step for i in range(360))
)
medium_step = Q(1,500)
medium_loss = max(
    1/denominator(l)-complement(l,l+medium_step)
    for l in (Q(13,10)+i*medium_step for i in range(100))
)
assert early_margin > Q(7,2000)
assert medium_loss < Q(1,160)
print(f'Exact early margin {early_margin}')
print(f'Exact intermediate loss upper bound {medium_loss}')

for size in range(8):
    for costs in combinations_with_replacement(range(1,9), size):
        edges = [(p,q) for p,q in combinations(range(size), 2)
                 if costs[p] <= 4 < costs[q] and costs[p]+2*costs[q] <= 13]
        wedges = [set(e) | set(f) for e,f in combinations(edges,2)
                  if len(set(e) & set(f)) == 1]
        assert (len(edges) > 0) >= len(edges)-len(wedges)
        assert all(sum(costs[i] for i in wedge) <= 13 for wedge in wedges)
print('Rational inequalities and bipartite wedge cases passed.')
