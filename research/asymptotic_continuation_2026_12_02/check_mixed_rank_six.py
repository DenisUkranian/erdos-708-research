"""Exact rational replay of the finite inequalities in MixedRankSix.md."""

from fractions import Fraction
from itertools import product
from math import comb


SHAPES = (
    ("3O", (0, 1, 1), ((), (), ())),
    ("3F", (0, 1, 2), ((), (), ())),
    ("4O", (0, 1, 2, 2), ((), (), (), ())),
    ("4F", (0, 1, 2, 3), ((), (), (), ())),
    ("5O", (0, 1, 2, 3, 3), ((), (), ((0, 1),),
          ((0, 1), (0, 2), (1, 2)), ((0, 1), (0, 2), (1, 2)))),
    ("5T", (0, 1, 2, 3, 4), ((), (), ((0, 1),),
          ((0, 1), (0, 2), (1, 2)), ((0, 1), (0, 2), (1, 2)))),
    ("5S", (0, 1, 2, 3, 4), ((), (), ((0, 1),),
          ((0, 1), (0, 2)), ((0, 1), (0, 2), (0, 3)))),
)


def check_target_tables():
    for count in range(6):
        gamma = Fraction(5 - count, 10)
        for successes in range(count + 1):
            baseline = Fraction(3 * successes * (5 - successes), 20)
            assert baseline + gamma * comb(count - successes, 2) <= 1
        if count:
            assert gamma * comb(count, 2) <= 1
            assert Fraction(3, 5) + gamma * (comb(count, 2) - count + 1) <= 1


def source_bound(weights, counts, pair_lists):
    bound = Fraction(0)
    for price, count, pairs in zip(weights, counts, pair_lists):
        if price == 0:
            continue
        predecessors = weights[:count]
        excess = [max(0, previous + price - 1) for previous in predecessors]
        total_excess = sum(excess)
        active = max(1, sum(previous + price >= 1 for previous in predecessors))
        product_bound = Fraction(active - 1, 2 * active) * total_excess**2
        synergy = 0
        for i, j in pairs:
            increment = min(price, max(0, weights[i] + weights[j] + price - 1))
            synergy += max(0, increment - excess[i] - excess[j])
        bound += (6 * total_excess + (5 - count) * synergy - 3 * product_bound / price) / 10
    return bound


def check_source_grids():
    total_checked = 0
    for name, counts, pair_lists in SHAPES:
        checked = 0
        for denominator in range(1, 7):
            values = [Fraction(numerator, denominator) for numerator in range(denominator + 1)]
            for weights in product(values, repeat=len(counts)):
                threshold = sum(weights) - 2
                if threshold < 0:
                    continue
                bound = source_bound(weights, counts, pair_lists)
                assert bound >= threshold, (name, weights, bound, threshold)
                checked += 1
        print(f"{name}: {checked:,} rational grid cases")
        total_checked += checked
    print(f"{total_checked:,} source cases and both target tables passed.")


if __name__ == "__main__":
    check_target_tables()
    check_source_grids()
