"""Independent exact replay of the mixed-third finite rational certificate."""
from fractions import Fraction as Q

B = Q(6932, 10000)
L = Q(3789, 1000)

def grid(first, end, step):
    for k in range(first, end, step):
        yield Q(k, 10000), Q(min(k + step, end), 10000)

def gap_three_halves(a, b):
    budget = L - a
    pair = b * min(B, budget)
    target = max(a / 2 - b**2 / 20, -Q(1, 6) + 2*a/3 - b**2/12)
    source = min(
        b/4 + b**3 / 24 + pair/4,
        b/3 + pair/6,
        b/15 + b**2 / 12 + budget/15 + pair/6,
        3*b**2 / 40 + 23*budget/180 + 17*pair/144,
    )
    return target - source

def gap_two(a, b):
    budget = L - a
    pair = b * min(B, budget)
    target = max(a - b**2/6, 4*a/5 - b**2/10)
    source = b**2/10 + 4*budget/15 + 2*pair/15
    return target - source

ranges = ((4000, 9500, 20), (9500, 11000, 2), (11000, 37890, 20))
min_three_halves = min(gap_three_halves(*cell) for g in ranges for cell in grid(*g))
min_two = min(gap_two(*cell) for cell in grid(16000, 37890, 100))
assert min_three_halves == Q(124379, 500000000) > Q(1, 5000)
assert min_two == Q(28553, 375000) > Q(1, 20)
print(min_three_halves, min_two)
