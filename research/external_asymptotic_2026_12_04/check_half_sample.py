#!/usr/bin/env python3
"""Exact small-case replay of the finite certificate in begcdn/erdos-708."""

from functools import cache
from itertools import combinations, product


def subdivisions(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


@cache
def sieve_bounds(row, spent, budget):
    if not row:
        return 1, 1
    cost, present = row[0]
    rest = row[1:]
    low, high = sieve_bounds(rest, spent, budget)
    if spent + cost > budget:
        return 0, (2 * high if present else high)
    if not present:
        return low, high
    take_low, take_high = sieve_bounds(rest, spent + cost, budget)
    return 2 * low - take_high, 2 * high - take_low


def hinge(threshold, load):
    return max(0, load - threshold)


def marginal(threshold, load, price):
    return hinge(threshold, load + price) - hinge(threshold, load)


def certificate(costs, weights, threshold, budget, mask):
    """Return the certificate multiplied by 2**len(costs)."""
    scale = 1 << len(costs)
    active = [i for i in range(len(costs)) if (mask >> i) & 1]
    total = scale * sum(marginal(threshold, 0, weights[i]) for i in active)
    for p, q in combinations(active, 2):
        tail = [i for i in active if i > q]
        for sample in subdivisions(tail):
            spent = costs[p] + costs[q] + sum(costs[i] for i in sample)
            if spent > budget:
                continue
            rest = tuple((costs[i], bool((mask >> i) & 1))
                         for i in range(q + 1, len(costs)) if i not in sample)
            lower, _ = sieve_bounds(rest, spent, budget)
            load = sum(weights[i] for i in sample)
            gain = (marginal(threshold, load + weights[q], weights[p])
                    - marginal(threshold, load, weights[p]))
            total += (scale >> (len(tail) + 1)) * lower * gain
    return total


def verify(costs, weights, unit, threshold, budget):
    """Check the hinges and support using integer-scaled prices and costs."""
    scale = 1 << len(costs)
    values = [certificate(costs, weights, threshold, budget, mask)
              for mask in range(scale)]
    mask_costs = [sum(cost for i, cost in enumerate(costs) if (mask >> i) & 1)
                  for mask in range(scale)]
    for mask, value in enumerate(values):
        load = sum(w for i, w in enumerate(weights) if (mask >> i) & 1)
        assert value <= scale * hinge(threshold, load), (mask, value)
        if mask_costs[mask] <= budget:
            assert value >= scale * hinge(2 * threshold, load), (mask, value)
    # Boolean Möbius inversion recovers the squarefree monomial coefficients.
    coefficients = values[:]
    for i in range(len(costs)):
        for mask in range(scale):
            if (mask >> i) & 1:
                coefficients[mask] -= coefficients[mask ^ (1 << i)]
    for cost, coefficient in zip(mask_costs, coefficients):
        if cost > budget:
            assert coefficient == 0, (cost, coefficient)
        assert -scale * unit <= 2 * coefficient <= 2 * scale * unit
    return len(values)


def main():
    tiny_pool = (13, 11, 7, 5)
    checks = 0
    for weights in product(range(4), repeat=len(tiny_pool)):
        for threshold in range(4):
            for limit in (13, 18, 21, 24, 30, 36):
                checks += verify(tiny_pool, weights, 3, threshold, limit)
    pool = (37, 37, 29, 23, 17, 13, 11, 7)
    for weights in ((7, 2, 7, 5, 1, 6, 4, 3), (1, 2, 2, 2, 5, 5, 5, 7),
                    (7, 7, 3, 3, 4, 4, 4, 7)):
        for threshold in range(10):
            for limit in (37, 53, 89, 120):
                checks += verify(pool, weights, 7, threshold, limit)
    print(f"{checks} exact mask and coefficient checks passed on additive costs")


if __name__ == "__main__":
    main()
