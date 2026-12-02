"""Exact replay of the common rank-five certificate on sample geometries."""

from fractions import Fraction
from itertools import combinations
from random import Random


def prefixes(items):
    return [items[:length] for length in range(len(items) + 1)]


def subset_mask(items):
    return sum(1 << index for index in items)


def lower_empty(mask, costs, budget):
    ordered = tuple(reversed(mask))
    result = 1
    for length in range(1, len(ordered) + 1):
        for chosen in combinations(ordered, length):
            if any(
                sum(costs[index] for index in prefix) + costs[prefix[-1]] > budget
                for prefix in prefixes(chosen)[2::2]
            ):
                continue
            result += (-1) ** length
    return result


def baseline(mask, costs, weights):
    payment = Fraction(0)
    for position, root in enumerate(mask):
        price = weights[root]
        if not price:
            continue
        signals = [
            max(0, weights[index] + price - 1) / price
            for index in mask[:position]
            if 2 * costs[index] + costs[root] <= 100
        ]
        payment += price * (
            2 * sum(signals) - sum(a * b for a, b in combinations(signals, 2))
        ) / 3
    return payment


def certificate_tables(costs, weights):
    labels = tuple(range(len(costs)))
    subsets = [
        subset for size in range(len(labels) + 1)
        for subset in combinations(labels, size)
    ]
    bases = {subset: baseline(subset, costs, weights) for subset in subsets}
    charges = []
    for chosen in combinations(labels, 4):
        budget = 100 - sum(costs[index] for index in chosen)
        if budget < costs[chosen[-1]]:
            continue
        slack = max(0, sum(weights[index] for index in chosen) - 1) - bases[chosen]
        assert slack >= 0
        if slack:
            forbidden = tuple(index for index in range(chosen[-1]) if index not in chosen)
            charges.append((subset_mask(chosen), forbidden, budget, slack))
    return subsets, bases, charges


def check(costs, prices, threshold):
    weights = [min(Fraction(price, threshold), Fraction(1)) for price in prices]
    remainders = [max(0, price - threshold) for price in prices]
    subsets, bases, charges = certificate_tables(costs, weights)
    checked_r5 = 0
    for subset in subsets:
        mask = subset_mask(subset)
        extra = sum(
            slack * lower_empty(tuple(index for index in forbidden if mask >> index & 1), costs, budget)
            for chosen, forbidden, budget, slack in charges
            if mask & chosen == chosen
        )
        actual = threshold * (bases[subset] + extra) + sum(remainders[i] for i in subset)
        load = sum(prices[i] for i in subset)
        assert actual <= max(0, load - threshold), (costs, prices, threshold, subset)
        if sum(costs[i] for i in subset) <= 100:
            assert len(subset) <= 5
            assert actual >= max(0, load - 100 - threshold), (costs, prices, threshold, subset)
            checked_r5 += len(subset) == 5
    return len(subsets), checked_r5


def main():
    rng = Random(708123)
    masks = rank_five = 0
    for sample in range(180):
        n = 6 + sample % 4
        pairs = sorted(
            (rng.randint(17, 21 if sample % 2 else 42), rng.randint(0, 100))
            for _ in range(n)
        )
        result = check(*zip(*pairs), rng.randint(25, 100))
        masks += result[0]
        rank_five += result[1]
    for price in (44, 45, 50, 66, 100):
        result = check((19,) * 9, (price,) * 9, 100)
        masks += result[0]
        rank_five += result[1]
    print(f"Verified {masks} target masks and {rank_five} feasible rank-five masks.")


if __name__ == "__main__":
    main()
