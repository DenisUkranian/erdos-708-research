"""Exact rational certificate for the five finite bands and tail at c=119/20.

Uses the definitions in J. Tripodo, Hexagon 2611.01306v1, Lemma 2, (B),
and Appendix A. Invoke with Python 3.9 or later. No external dependencies.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, factorial, isqrt, prod


C = F(119, 20)
KAPPA = F(16, 17)
T = KAPPA * C
H = F(1025, 1024)
GRID = 256
PARAMS = [(2524, 454), (1742, 508), (1333, 401), (1161, 360), (1080, 347)]
BUDGETS = [690635058, 238780075, 52726926, 11233202, 1850159]


def primes_up_to(limit):
    return [n for n in range(2, limit + 1)
            if all(n % p for p in range(2, isqrt(n) + 1))]


PRIMES = primes_up_to(2000)


@lru_cache(None)
def comparison_product(h, j):
    assert j + h <= len(PRIMES)
    return prod(PRIMES[:j]) * prod(F(p - 1, p) for p in PRIMES[j:j + h])


def root_lower_bound(alpha):
    scale = 10**8
    upper = (1 - alpha) * scale**GRID
    left, right = 0, scale
    while left + 1 < right:
        mid = (left + right) // 2
        if mid**GRID <= upper:
            left = mid
        else:
            right = mid
    root = F(left, scale)
    assert root**GRID <= 1 - alpha
    return root


def band(index):
    denominator = 32 << index
    b = F(16, denominator)
    K, alpha = (F(x, 1000) for x in PARAMS[index])
    delta = b / GRID
    root = root_lower_bound(alpha)
    scale = 10**13
    power = scale
    factors = []
    for i in range(ceil(K / delta)):
        power = ceil(power / root)
        factors.append((1 - i * delta / K) * F(power, scale))

    @lru_cache(None)
    def outside_max(s):
        return max(x / (s - 1 + i * delta) for i, x in enumerate(factors))

    best = F(0)
    cells = 0
    for j in range(16, 33 if index == 0 else 32):
        theta = F(j, denominator)
        coins = sorted({k << power for k in range(16, 32) for power in range(7)
                        if j <= k << power <= denominator})
        ranks = {0: 0}
        for n in range(1, denominator + 1):
            previous = [ranks[n - k] for k in coins if n - k in ranks]
            if previous:
                ranks[n] = 1 + max(previous)
        for n in range(denominator - j + 1, denominator + 1):
            if n not in ranks:
                continue
            cells += 1
            h = 1 + ranks[n]
            s = F(n + j, denominator)
            a = (T - 1 + theta - s) / theta
            m, m0 = int(a) + 1, int((T - 2) / theta) + 1
            d = (1 - 2**h / comparison_product(h, m0)
                 - (1 + 2**h / comparison_product(h, m0 - 1)) * H / K)
            assert d > 0
            eps = []
            for r in range(2, m + 1):
                v = int(r * a / (r - 1))
                assert v >= r and v > a
                factor = 1 + 2**(h - 1) / comparison_product(h, m - r)
                eps.append(theta * (v - a) * (H / theta)**r
                           * F(factorial(v - r), factorial(v)) * factor)
            cost = min(eps) * outside_max(s) / (KAPPA * d * alpha**h)
            best = max(best, cost)
    numerator = ceil(10**9 * best)
    assert numerator == BUDGETS[index]
    return cells, numerator


def main():
    gap = 1 - F(1, 2310)
    assert gap * H - H**7 / factorial(7) - (6 - C) * H**6 / factorial(6) > 1
    assert T - 2 > F(7, 2)
    assert (6 - C) * KAPPA == F(4, 85)
    assert F(7, 2)**4 < F(17, 16)**85
    z = (F(9, 13) * F(17, 16))**32
    w = (F(25, 52) * F(17, 16))**32
    tail = 3 * (F(125, 8) * z / (1 - z) + F(34875, 128) * 32 * w / (1 - 2 * w))
    assert tail < F(2542, 10**6)
    results = [band(i) for i in range(5)]
    assert sum(cells for cells, _ in results) == 1581
    assert F(sum(v for _, v in results), 10**9) + tail < 1
    print('1581 cells verified. Upper band numerators over 10^9:', BUDGETS)
    print('Upper tail bound: 2542/1000000. Total budget < 997768/1000000.')


if __name__ == '__main__':
    main()
