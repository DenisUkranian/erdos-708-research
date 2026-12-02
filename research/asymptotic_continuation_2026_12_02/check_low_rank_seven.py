"""Exact rational check for the four-variable source inequality."""
from fractions import Fraction as Q
from itertools import combinations, product

ROWS = (
    [((1, 0, 0, 0), q) for q in [Q(1, 2), Q(1), Q(3, 2)]]
    + [(tuple(int(i == j) for i in range(4)), q)
       for j in range(1, 4) for q in [Q(0), Q(2, 5), Q(1, 2)]]
    + [((1, 1, 1, 1), q) for q in [Q(2), Q(5, 2)]]
    + [(tuple(int(i != j) for i in range(4)), Q(2)) for j in range(1, 4)]
    + [(tuple(2 if i == 0 else 3 if i == j else 0 for i in range(4)), Q(3))
       for j in range(1, 4)]
    + [(tuple(1 if i == 0 else 0 if i == j else 3 for i in range(4)), Q(9, 2))
       for j in range(1, 4)]
)

def intersection(rows):
    matrix = [[Q(c) for c in cs] + [v] for cs, v in rows]
    for i in range(4):
        pivot = next((j for j in range(i, 4) if matrix[j][i]), None)
        if pivot is None:
            return None
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        scale = matrix[i][i]
        matrix[i] = [x / scale for x in matrix[i]]
        for j in range(4):
            if j != i:
                scale = matrix[j][i]
                matrix[j] = [x - scale*y for x, y in zip(matrix[j], matrix[i])]
    return tuple(row[-1] for row in matrix)

def nodes():
    result = set()
    for rows in combinations(ROWS, 4):
        w = intersection(rows)
        if w is not None:
            a, *ts = w
            if Q(1, 2) <= a <= Q(3, 2) and all(0 <= t <= Q(1, 2) for t in ts) and sum(w) >= 2:
                result.add(w)
    return sorted(result)

def root_bound(t, a, u, n, g, high):
    theta = Q(3, 2) if high else Q(1)
    c = Q(6 - n, 12)
    d = Q(6 - n, 9 if high else 10)
    d = min(d, 3*c / (theta*(n-2)))
    r = max(u-Q(1, 2), 0)
    m = min(t, u)
    z = min(t, a+t-1)
    return (
        d*g*m + d*(z-m) + (c*n*(n-1)/2-theta*d*g)*r
        + (c-theta*d*(n-2)/3)*max(2*a+3*t-3-3*r, 0)
    )

def cases(node):
    a, *ts = node
    branches = [([False] if t < Q(2, 5) else [True] if t > Q(2, 5) else [False, True])
                for t in ts]
    u = sum(node)-2
    for s5, s6, highs in product([(3, 1), (4, 3)], [(3, 1), (4, 4), (5, 6)], product(*branches)):
        types = [(3, 1), s5, s6]
        values = [root_bound(t, a, u, n, g, h) for t, (n, g), h in zip(ts, types, highs)]
        yield max(a-1, Q(0))/3+sum(values)-u

if __name__ == '__main__':
    vertices = nodes()
    deltas = [u for w in vertices for u in cases(w)]
    assert min(deltas) >= 0, min(deltas)
    print(len(vertices), len(deltas), min(deltas))
