"""Exact obstruction and out-of-span graph certificate on seven labels."""

COSTS = (9, 15, 16, 22, 23, 24, 25)
PRICES = (10, 25, 5, 30, 80, 70, 85)
BUDGET = 100
ALL_MASKS = range(1 << len(COSTS))


def mask(labels):
    return sum(1 << label for label in labels)


SOURCE = tuple(map(mask, (
    (0, 2, 3), (0, 2, 3), (0, 2, 3, 4, 5), (0, 2, 3, 4, 6),
    (5, 6), (5, 6), (0, 4, 5, 6), (2, 4, 5, 6), (3, 4, 5, 6),
    (0,), (0,), (2,), (2,), (3,), (3,), (), (),
)))
TARGET = tuple(map(mask, (
    (0, 4), (2, 4), (3, 4), (0, 2, 3, 4), (0, 2, 3, 4),
    (0, 5), (2, 5), (3, 5), (0, 2, 3, 5),
    (0, 6), (2, 6), (3, 6), (0, 2, 3, 6), (5,), (5,), (6,), (6,),
)))


def labels(bits):
    return tuple(label for label in range(len(COSTS)) if bits & (1 << label))


def submasks(bits):
    submask = bits
    while submask:
        yield submask
        submask = (submask - 1) & bits


def total(data, bits):
    return sum(data[label] for label in labels(bits))


def hinge(bits, threshold):
    return max(0, total(PRICES, bits) - threshold)


def kept_in_sieve(residual, chosen):
    cost = 0
    for position, label in enumerate(reversed(labels(chosen)), start=1):
        cost += COSTS[label]
        if position % 2 == 0 and cost + COSTS[label] > residual:
            return False
    return True


def residual_emptiness(residual, present):
    return 1 + sum(
        (-1) ** chosen.bit_count()
        for chosen in submasks(present)
        if kept_in_sieve(residual, chosen)
    )


def atoms():
    for root, root_cost in enumerate(COSTS):
        for prefix in range(1, 1 << root):
            residual = BUDGET - root_cost - total(COSTS, prefix)
            last = prefix.bit_length() - 1
            forbidden = ((1 << last) - 1) & ~prefix
            if all(COSTS[label] <= residual for label in labels(forbidden)) and residual >= 0:
                yield prefix | (1 << root), residual, forbidden


def atom_value(atom, bits):
    prefix_and_root, residual, forbidden = atom
    if bits & prefix_and_root != prefix_and_root:
        return 0
    return residual_emptiness(residual, bits & forbidden)


def graph(bits):
    edges = ((4, 5, 20), (4, 6, 30), (5, 6, 20))
    return sum(charge for first, second, charge in edges
               if bits & (1 << first) and bits & (1 << second))


def main():
    assert all(total(COSTS, bits) <= BUDGET for bits in SOURCE)
    assert len(SOURCE) == len(TARGET) == 17
    for index in range(len(COSTS)):
        bit = 1 << index
        assert sum(bool(row & bit) for row in SOURCE) == sum(bool(row & bit) for row in TARGET)
    generators = tuple(atoms())
    for atom in generators:
        assert sum(atom_value(atom, bits) for bits in SOURCE) == sum(
            atom_value(atom, bits) for bits in TARGET
        ), atom
    assert sum(hinge(bits, 200) for bits in SOURCE) == 160
    assert sum(hinge(bits, 100) for bits in TARGET) == 120
    for bits in ALL_MASKS:
        assert graph(bits) <= hinge(bits, 100), bits
        if total(COSTS, bits) <= BUDGET:
            assert graph(bits) >= hinge(bits, 200), bits
    print(f"Exact equality for {len(generators)} guarded-prefix atoms.")
    print("Hinge sums: source 160/100 and target 120/100.")
    print("Three admissible edges satisfy both signs on all 128 masks.")


if __name__ == "__main__":
    main()
