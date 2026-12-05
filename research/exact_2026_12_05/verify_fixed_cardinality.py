"""Verify the finite middle-length range for |A| <= K, given the M<=2400 check."""
from collections import Counter
from math import isqrt
import sys

from verify_cofactor_hall import verify_hall


def prime_power_lists(limit):
    result = []
    for p in range(2, limit + 1):
        if any(p % k == 0 for k in range(2, isqrt(p) + 1)):
            continue
        q = p
        powers = []
        while q <= limit:
            powers.append(q)
            q *= p
        result.append(powers)
    return result


def potential_rows(k, cutoff):
    """Enumerate all rows with at least three full prime powers, each at most 2K."""
    power_lists = prime_power_lists(2 * k)
    rows = []

    def extend(j, value, powers):
        if len(powers) >= 3:
            blocks = [1]
            for q in powers:
                blocks += [b * q for b in blocks]
            smaller = sorted(b for b in blocks if b * b <= value)
            rows.append((value, value // max(powers), smaller))
        for index in range(j, len(power_lists)):
            for q in power_lists[index]:
                if value * q > cutoff:
                    break
                extend(index + 1, value * q, powers + [q])

    extend(0, 1, [])
    rows.sort()
    return rows


def hard_demand(k, lo, hi, rows):
    counts = Counter()
    for value, cofactor, smaller in rows:
        if value > hi:
            break
        if cofactor * k <= lo:
            continue
        if any(e * (2 * k - 1) <= lo and (value // e) * k <= lo for e in smaller):
            continue
        counts[cofactor] += 1
    return counts


def check_block(k, lo, hi, rows):
    if hi >= 2 * lo:
        raise ValueError("Block too wide for the prime-power cutoff")
    counts = hard_demand(k, lo, hi, rows)
    passed, nodes = verify_hall(lo, counts, size_cap=k - 2)
    if passed:
        print(f"PASS {lo}..{hi} labels={len(counts)} nodes={nodes}", flush=True)
        return
    if lo == hi:
        raise RuntimeError(f"Hall check unresolved at M={lo}")
    mid = (lo + hi) // 2
    check_block(k, lo, mid, rows)
    check_block(k, mid + 1, hi, rows)


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) == 2 else 100
    if k < 2 or len(sys.argv) > 2:
        raise SystemExit("Usage: python verify_fixed_cardinality.py [K>=2]")
    cutoff = 2 * k**3
    rows = potential_rows(k, cutoff)
    start = 2401
    while start < cutoff:
        end = min(cutoff - 1, start + start // 16)
        check_block(k, start, end, rows)
        start = end + 1
    print(f"PASS K={k}, all 2400 < M < {cutoff}; potential rows={len(rows)}")
