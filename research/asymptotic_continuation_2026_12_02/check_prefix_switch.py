"""Replay the one-switch certificate on small mixed-parity complexes."""
from itertools import combinations
from random import Random


def submasks(bits):
    subset = bits
    while True:
        yield subset
        if subset == 0:
            return
        subset = (subset - 1) & bits


def subset_sums(weights):
    sums = [0] * (1 << len(weights))
    for index, weight in enumerate(weights):
        for subset in range(1 << index):
            sums[subset | (1 << index)] = sums[subset] + weight
    return sums


def certify(costs, weights, budget, d, price_unit, small_count, small_phase):
    count = len(costs)
    cost = subset_sums(costs)
    load = subset_sums(weights)
    polynomial = [0] * (1 << count)

    def charged(mask):
        if mask == 0:
            return True
        phase = small_phase if mask.bit_length() <= small_count else 1 - small_phase
        return mask.bit_count() % 2 == phase

    for root in range(count):
        root_bit = 1 << root

        def inc(previous_load):
            return max(0, previous_load + weights[root] - d) - max(0, previous_load - d)

        polynomial[root_bit] += inc(0)
        for prefix in range(1, root_bit):
            if not charged(prefix):
                continue
            forbidden = ((1 << (prefix.bit_length() - 1)) - 1) & ~prefix
            anchor = prefix | root_bit
            residual = budget - cost[anchor]
            if residual < 0 or (forbidden and costs[forbidden.bit_length() - 1] > residual):
                continue
            previous = prefix ^ (1 << (prefix.bit_length() - 1))
            while not charged(previous):
                previous ^= 1 << (previous.bit_length() - 1)
            coefficient = inc(load[prefix]) - inc(load[previous])
            if coefficient == 0:
                continue
            polynomial[anchor] += coefficient

            def lower_emptiness_node(node, smallest):
                even = node.bit_count() % 2 == 0
                if even and cost[node] + costs[smallest] > residual:
                    return
                monomial = node | anchor
                assert cost[monomial] <= budget
                polynomial[monomial] += coefficient if even else -coefficient
                for label in range(smallest):
                    if (forbidden >> label) & 1:
                        lower_emptiness_node(node | (1 << label), label)

            for index in range(prefix.bit_length() - 1):
                if (forbidden >> index) & 1:
                    lower_emptiness_node(1 << index, index)

    # Evaluate every mask by the Boolean zeta transform.
    values = polynomial[:]
    for index in range(count):
        bit = 1 << index
        for mask in range(1 << count):
            if mask & bit:
                values[mask] += values[mask ^ bit]
    for mask, value in enumerate(values):
        assert value <= max(0, load[mask] - d), (costs, weights, d, mask, value)
        if cost[mask] <= budget:
            assert value >= max(0, load[mask] - d - price_unit), (costs, weights, d, mask, value)
    return len(values)


if __name__ == "__main__":
    random = Random(20261202)
    checks = 0
    for rank in range(3, 7):
        costs = [rank - 1] * rank + [rank] * rank
        weights = [45] * (2 * rank)
        checks += certify(costs, weights, rank * rank, 100, 100, rank, (rank + 1) % 2)
        for iteration in range(60):
            weights = [random.randint(0, 50) for label in costs]
            checks += certify(costs, weights, rank * rank, random.randint(0, 100), 100, rank, (rank + 1) % 2)
    for rank in (4, 6):
        costs = [rank - 1] * rank + [rank] * rank
        for iteration in range(60):
            weights = [random.randint(50, 100) for label in costs]
            checks += certify(costs, weights, rank * rank, random.randint(0, 100), 100, rank, 1)
    print(f"{checks} exact source and target mask evaluations passed")
