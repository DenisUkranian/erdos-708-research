"""Certify a 2n-2 cover for n >= 2 and max(A) <= 2400.

Uses integer arithmetic and Python 3.9+ standard library only. Each line from
the verifier covers a closed interval of maxima and *all* integer translates.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, lcm
import sys


def full_prime_powers(value):
    powers = []
    trial = 2
    while trial * trial <= value:
        if value % trial == 0:
            power = 1
            while value % trial == 0:
                power *= trial
                value //= trial
            powers.append(power)
        trial += 1
    if value > 1:
        powers.append(value)
    return powers


def all_demands(upper):
    counts = Counter()
    for row in range(2, upper + 1):
        powers = full_prime_powers(row)
        if len(powers) >= 3:
            counts[row // max(powers)] += 1
    return counts


@lru_cache(maxsize=8192)
def residue_counts(moduli):
    period = lcm(*moduli)
    valid = [int(all(k % q for q in moduli)) for k in range(period)]
    prefix = [0]
    for flag in valid * 2:
        prefix.append(prefix[-1] + flag)
    return period, sum(valid), prefix


@lru_cache(maxsize=65536)
def min_uncovered(moduli, length):
    if not moduli:
        return length
    period, count, prefix = residue_counts(moduli)
    cycles, remainder = divmod(length, period)
    return cycles * count + min(prefix[k + remainder] - prefix[k] for k in range(period))


def new_sites(length, divisor, earlier):
    """Lower bound for multiples of divisor outside every earlier bank."""
    count = length // divisor
    primitive = []
    for q in sorted({other // gcd(divisor, other) for other in earlier}):
        if q == 1:
            return 0
        if all(q % prev for prev in primitive):
            primitive.append(q)
    period = 1
    periodic = []
    lost = 0
    for q in primitive:
        enlarged = lcm(period, q)
        if enlarged <= 3000:
            periodic.append(q)
            period = enlarged
        else:
            lost += (count + q - 1) // q
    return max(0, min_uncovered(tuple(periodic), count) - lost)


def verify_hall(length, counts, size_cap=None):
    divisors = sorted(counts, key=lambda d: -counts[d] * 100000 // (d*d))
    if size_cap is not None:
        divisors = sorted(divisors)
    n = len(divisors)
    demand = [counts[d] for d in divisors]
    # A future included bank grows by at least its new sites outside all
    # preceding banks. Only uncovered demand can worsen the Hall margin.
    suffix = [0] * (n + 1)
    for i in reversed(range(n)):
        guaranteed = new_sites(length, divisors[i], divisors[:i])
        suffix[i] = suffix[i + 1] + max(0, demand[i] - guaranteed)
    singles = [length // d for d in divisors]
    overlaps = [[(length + lcm(d, e) - 1) // lcm(d, e) for e in divisors]
                for d in divisors]
    nodes = 0

    def visit(i, selected, requested, union_lower):
        nonlocal nodes
        nodes += 1
        possible = requested + suffix[i]
        if size_cap is not None:
            possible = min(possible, size_cap)
        # The minimum is sufficient if either the capped demand has been paid
        # already or the guaranteed future gains pay the remaining deficit.
        if union_lower >= 2 + possible:
            return True
        if i == n:
            return requested == 0 or union_lower >= 2 + possible
        if not visit(i + 1, selected, requested, union_lower):
            return False
        new_lower = max(union_lower, singles[i],
                        union_lower + singles[i] - sum(overlaps[i][j] for j in selected))
        if len(selected) >= 2:
            new_lower = max(new_lower, union_lower + new_sites(
                length, divisors[i], [divisors[j] for j in selected]))
        for j in selected:
            new_lower = max(new_lower, singles[i] + singles[j] - overlaps[i][j])
        return visit(i + 1, selected + [i], requested + demand[i], new_lower)

    return visit(0, [], 0, 0), nodes


def verify_range(lo, hi):
    passed, nodes = verify_hall(lo, all_demands(hi))
    if passed:
        print(f"PASS {lo}..{hi} nodes={nodes}", flush=True)
        return
    if lo == hi:
        raise RuntimeError(f"Hall check unresolved at M={lo}")
    mid = (lo + hi) // 2
    verify_range(lo, mid)
    verify_range(mid + 1, hi)


if __name__ == "__main__":
    stop = int(sys.argv[1]) if len(sys.argv) == 2 else 2400
    if stop < 2 or len(sys.argv) > 2:
        raise SystemExit("Usage: python verify_cofactor_hall.py [integer-endpoint>=2]")
    start = 2
    while start <= stop:
        end = min(stop, start + max(10, start // 32))
        verify_range(start, end)
        start = end + 1
    print(f"PASS all 2 <= M <= {stop}")

