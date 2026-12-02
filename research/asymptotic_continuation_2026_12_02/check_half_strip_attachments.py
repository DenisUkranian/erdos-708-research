from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def omission_probability(rank, source_size, sample_size, hit_count):
    numerator = sum(
        comb(source_size, hits) * comb(rank - source_size, sample_size - hits)
        for hits in range(hit_count, min(source_size, sample_size) + 1)
        if sample_size - hits <= rank - source_size
    )
    return Fraction(numerator, comb(rank, sample_size))


def first_increment_residue(low_rank, upper_rank, source_size, term_size):
    first = upper_rank - 2 * max(0, (low_rank - term_size + 1) // 2) + 1
    if first > upper_rank:
        return Fraction(1), first - term_size
    if source_size >= first:
        return Fraction(0), first - term_size
    separation = first - source_size
    fit_value = sum(
        Fraction(
            term_size
            * comb(separation + index - 1, index)
            * factorial(first - term_size)
            * factorial(term_size + index - 1),
            factorial(first + index),
        )
        for index in range(upper_rank - first + 1)
    )
    return 1 - fit_value * comb(source_size, term_size), first - term_size


def check_first_increment():
    count = 0
    for upper_rank in range(2, 15):
        for low_rank in range(1, upper_rank + 1):
            sample_size = upper_rank - low_rank + 1
            for source_size in range(1, upper_rank + 1):
                for term_size in range(1, source_size + 1):
                    loss, first_count = first_increment_residue(
                        low_rank, upper_rank, source_size, term_size
                    )
                    hits = source_size - term_size + 1
                    assert 0 <= loss <= omission_probability(
                        upper_rank, source_size, sample_size, hits
                    )
                    if loss:
                        assert loss == omission_probability(
                            upper_rank, source_size, first_count, hits
                        )
                    count += 1
    return count


def check_joint_bound():
    count = 0
    for rank in (2, 4, 6):
        half_sets = list(combinations(range(rank), rank // 2))
        extended_sets = list(combinations(range(rank), rank // 2 + 1))
        prices = [Fraction(i, 3) for i in range(4)]
        for weights in product(prices, repeat=rank):
            load = sum(weights)
            if load < 1:
                continue
            second_loss = Fraction(0)
            for removed in extended_sets:
                retained = load - sum(weights[i] for i in removed)
                gap = max(Fraction(0), 1 - retained)
                second_loss += sum(min(weights[i], gap) for i in removed) - gap
            half_gap = Fraction(0)
            for removed in half_sets:
                retained = load - sum(weights[i] for i in removed)
                half_gap += max(Fraction(0), 1 - retained)
            assert second_loss / len(extended_sets) + 2 * half_gap / len(half_sets) <= 1
            count += 1
    return count


if __name__ == "__main__":
    print(f"First-increment omitted-node comparisons: {check_first_increment():,}")
    print(f"Joint half-omission payment checks: {check_joint_bound():,}")
