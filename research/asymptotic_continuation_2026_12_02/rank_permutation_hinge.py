from fractions import Fraction as Q
from functools import cache
from math import comb, prod
from random import Random


@cache
def interpolation_nodes(k, r):
    start = k if (r - k) % 2 else k + 1
    return tuple(range(start, r + 1))


@cache
def psi(k, r, n):
    return psi_at_nodes(k, interpolation_nodes(k, r), n)


@cache
def psi_at_nodes(k, nodes, n):
    if n in nodes:
        return Q(1, comb(n, k))
    return sum(
        (
            Q(1, comb(t, k)) *
            prod(Q(n - u, t - u) for u in nodes if u != t)
            for t in nodes
        ),
        Q(0),
    )


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def proper_submasks(mask):
    sub = (mask - 1) & mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def rank_polynomial(values, r, kernel=psi):
    count = len(values)
    assert values[0] == 0
    c = [Q(0)] * count
    for mask in range(1, count):
        c[mask] = sum((values[mask] - values[mask ^ bit] for bit in bits(mask)), Q(0)) / mask.bit_count()
        assert c[mask] >= 0
    result = [Q(0)] * count
    for mask in range(1, count):
        n = mask.bit_count()
        submasks = (mask, *proper_submasks(mask))
        result[mask] = sum(
            (c[sub] * kernel(sub.bit_count(), r, n)
             for sub in submasks if sub.bit_count() <= r),
            Q(0),
        )
        assert result[mask] <= values[mask]
        if kernel is psi and n <= r:
            loss = Q(n, r) * c[mask] if (r - n) % 2 == 0 else 0
            assert values[mask] - result[mask] == loss
            assert result[mask] >= 0
    return result


def verify_case(cheap, exceptional, r, residual, threshold, allow_two=False):
    cheap_count = 1 << len(cheap)
    exceptional_count = 1 << len(exceptional)
    w_cheap = [sum((cheap[bit.bit_length() - 1] for bit in bits(mask)), Q(0))
               for mask in range(cheap_count)]
    f0 = [max(0, w - threshold) for w in w_cheap]
    tail = []
    base = rank_polynomial(f0, r)
    for w, limit in zip(exceptional, residual, strict=True):
        b = max(0, w - threshold)
        values = [max(0, x + w - threshold) - b - f for x, f in zip(w_cheap, f0)]
        tail.append([b + v for v in rank_polynomial(values, limit)])
    values = []
    admissible = []
    for mask_h in range(exceptional_count):
        active = tuple(bit.bit_length() - 1 for bit in bits(mask_h))
        w_h = sum((exceptional[i] for i in active), Q(0))
        for mask_c in range(cheap_count):
            n = mask_c.bit_count()
            w = w_h + w_cheap[mask_c]
            g = base[mask_c] + sum(tail[i][mask_c] for i in active)
            assert g <= max(0, w - threshold)
            allowed = (not active and n <= r) or (len(active) == 1 and n <= residual[active[0]])
            if allow_two and len(active) == 2 and n <= min(residual[i] for i in active):
                assert threshold == 1 and r >= 2 and all(residual[i] >= 2 for i in active)
                allowed = True
            if allowed:
                assert max(0, w - threshold - 1) <= g
            values.append(g)
            admissible.append(allowed)
    for i in range(len(cheap) + len(exceptional)):
        for mask in range(cheap_count * exceptional_count):
            if mask & (1 << i):
                values[mask] -= values[mask ^ (1 << i)]
    for mask, value in enumerate(values):
        assert admissible[mask] or value == 0
        if mask:
            assert abs(value) <= 3 ** mask.bit_count()
    return cheap_count * exceptional_count


def one_less(k, r, n):
    start = k + 1 if (r - k) % 2 == 0 else k + 2
    return psi_at_nodes(k, tuple(range(start, r + 1)), n)


def adjusted_base(k, r, n):
    if k == 2 and r % 2 == 0:
        return psi_at_nodes(k, tuple(j for j in range(2, r + 1) if j != r - 2), n)
    return psi(k, r, n)


def verify_split_kernels():
    checked = 0
    for r in range(1, 30):
        for k in range(1, r + 1):
            for n in range(k, 40):
                exact = Q(1, comb(n, k))
                g = one_less(k, r, n)
                assert g <= exact
                if n <= r:
                    if n == k:
                        error = Q(k, r) if (r-k) % 2 == 0 else Q(k*(2*r-k-1), r*(r-1))
                    elif n == k + 1 and (r-k) % 2:
                        error = Q(k*(k+1),r*(r-1))
                    else:
                        error = Q(0)
                    assert g == exact*(1-error)
                if r >= 6:
                    adjusted = adjusted_base(k, r, n)
                    assert adjusted <= exact
                    if k == 2 and r % 2 == 0 and n <= r:
                        loss = Q(2, r)*exact if n == r-2 else 0
                        assert adjusted == exact - loss
                checked += 1
    return checked


def verify_split_mask(cheap, expensive, rank):
    q = len(cheap)
    n = q + len(expensive)
    w_cheap = [sum((cheap[bit.bit_length() - 1][1] for bit in bits(mask)), Q(0))
               for mask in range(1 << q)]
    f0 = [max(0,w-1) for w in w_cheap]
    base = rank_polynomial(f0,rank,adjusted_base)
    tail = []
    for cost, price in expensive:
        horizon = rank*(1-cost)
        horizon = horizon.numerator//horizon.denominator + 1
        values = [max(0,w+price-1)-f for w,f in zip(w_cheap,f0)]
        tail.append(rank_polynomial(values,horizon,one_less))
    cache_values = []
    allowed = []
    weights = cheap + expensive
    for mask in range(1 << n):
        cm = mask & ((1 << q) - 1)
        hm = mask >> q
        active = tuple(bit.bit_length()-1 for bit in bits(hm))
        g = base[cm] + sum((tail[i][cm] for i in active), Q(0))
        load = w_cheap[cm] + sum((expensive[i][1] for i in active),Q(0))
        assert g <= max(0, load-1)
        mask_cost = sum((weights[bit.bit_length()-1][0] for bit in bits(mask)), Q(0))
        if mask_cost <= 1:
            assert max(0,load-2) <= g
        allowed.append(mask_cost <= 1)
        cache_values.append(g)
    for i in range(n):
        for mask in range(1 << n):
            if mask & (1 << i):
                cache_values[mask] -= cache_values[mask ^ (1 << i)]
    assert all(ok or value == 0 for ok,value in zip(allowed,cache_values))
    return 1 << n


def main():
    kernel_checks = 0
    for r in range(1, 20):
        for k in range(1, r+1):
            for n in range(k, 51):
                actual = psi(k, r, n)
                expected = Q(1, comb(n, k))
                assert actual <= expected
                if n <= r:
                    error = Q(k, r) if n == k and (r-k) % 2 == 0 else 0
                    assert actual == expected - error
                kernel_checks += 1
    rng = Random(884308)
    mask_checks = 0
    for _ in range(60):
        n, m = rng.randrange(1, 9), rng.randrange(4)
        prices = [Q(rng.randrange(11), 10) for _ in range(n + m)]
        rank = rng.randrange(n + 1)
        residual = [rng.randrange(rank + 1) for _ in range(m)]
        threshold = Q(rng.randrange(11), 10)
        mask_checks += verify_case(prices[:n], prices[n:], rank, residual, threshold)
    for _ in range(40):
        n, m = rng.randrange(2, 9), rng.randrange(2, 5)
        prices = [Q(rng.randrange(11), 10) for _ in range(n + m)]
        rank = rng.randrange(2, n+1)
        residual = [rng.randrange(2, rank + 1) for _ in range(m)]
        mask_checks += verify_case(prices[:n], prices[n:], rank, residual, Q(1), allow_two=True)
    split_checks = verify_split_kernels()
    for _ in range(45):
        n, m = rng.randrange(2, 8), rng.randrange(1, 5)
        rank = rng.randrange(39, 49)
        cheap = [
            (Q(1,rank+1)+(Q(1,rank)-Q(1,rank+1))*Q(rng.randrange(1,11),10),
             Q(rng.randrange(11),10))
            for _ in range(n)
        ]
        expensive = [
            (rng.choice([Q(1)-Q(4,2*rank+1), Q(17,50), Q(51,100), Q(2,3)]),
             Q(rng.randrange(11),10))
            for _ in range(m)
        ]
        mask_checks += verify_split_mask(cheap, expensive, rank)
    print(f"Exact checks passed for {kernel_checks+split_checks} kernel entries and {mask_checks} masks.")


if __name__ == "__main__":
    main()
