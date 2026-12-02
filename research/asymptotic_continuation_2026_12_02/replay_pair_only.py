from array import array
from itertools import combinations
from math import isqrt

M = 10_046_074
X = 2_133_581_607
P = [p for p in range(263, 1008)
     if all(p % d for d in range(2, isqrt(p) + 1))]
assert len(P) == 113 and M % (P[0] * P[1]) == 0
assert P[0]**3 > M and P[-1]**2 < M and X + M < P[0]**4

rows = sum(M // (p*q) for p, q in combinations(P, 2))
occurrence = array('B', [0]) * (M + 1)
valuation = array('B', [0]) * (M + 1)
for p in P:
    first = p - (X % p)
    for i in range(first, M + 1, p):
        occurrence[i] += 1
        valuation[i] += 1
    power = p*p
    while power <= X + M:
        first = power - (X % power)
        for i in range(first, M + 1, power):
            valuation[i] += 1
        power *= p

pairs = sum(k * (k - 1) // 2 for k in occurrence)
triples = occurrence.count(3)
repeats = sum(valuation) - sum(occurrence)
assert max(occurrence) == 3
hinge = sum(max(k - 1, 0) for k in valuation)
assert hinge == pairs - triples + repeats
assert (rows, pairs, triples, repeats, hinge) == (217230, 220397, 15146, 4595, 209846)
assert 2*rows - hinge == 224614 > rows
print(rows, pairs, triples, repeats, hinge, 2*rows-hinge)
