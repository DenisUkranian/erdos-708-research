#!/usr/bin/env python3
"""Finite conditional lifting for Erdős–Surányi 708.

For successive n, check g(n-1) <= B implies g(n) <= B+2.
Use the specified starting bound as an explicit premise. The proof of the large-M cutoff
and of the implication certified by this search is in the accompanying note.
The script exits with a nonzero status at its first unresolved length.
"""
from __future__ import annotations

import argparse
import functools
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

cache = functools.lru_cache(maxsize=None)


@cache
def factorization(value):
    """Return (prime, exponent) pairs using trial division."""
    factors = []
    p = 2
    while p * p <= value:
        exponent = 0
        while value % p == 0:
            value //= p
            exponent += 1
        if exponent:
            factors.append((p, exponent))
        p = 3 if p == 2 else p + 2
    if value > 1:
        factors.append((value, 1))
    return tuple(factors)


@cache
def divisors(value):
    result = [1]
    for p, exponent in factorization(value):
        result = [d * p ** j for d in result for j in range(exponent + 1)]
    return tuple(sorted((d for d in result if d > 1), reverse=True))


def prime_list(limit):
    return [p for p in range(2, limit + 1) if factorization(p) == ((p, 1),)]


def smooth_numbers(primes, limit):
    """All positive numbers <= limit supported on these distinct primes."""
    values = [1]
    for p in primes:
        extra = []
        for base in values:
            number = base * p
            while number <= limit:
                extra.append(number)
                number *= p
        values.extend(extra)
    return sorted(values)


def make_basic_threshold(budget):
    @cache
    def threshold(value, slots):
        # The product of the whole interval pays the original demand.
        # Hence a remaining unit of prime valuation costs at most one site.
        if sum(e for _, e in factorization(value)) <= slots:
            return 0
        if slots == 0:
            return math.inf
        return min(max(d * (budget - slots + 1),
                       threshold(value // d, slots - 1))
                   for d in divisors(value))
    return threshold


def factorial_valuation(length, p):
    result = 0
    while length:
        length //= p
        result += length
    return result


def forced_residual(length, divisor, remaining, cap):
    """Residual after learning that every target multiple of divisor is used."""
    count = length // divisor
    vp_divisor = dict(factorization(divisor))
    reduced = 1
    for p, e in factorization(remaining):
        supplied = count * vp_divisor.get(p, 0) + factorial_valuation(count, p)
        reduced *= p ** max(0, min(e, cap[p] - supplied))
    return reduced


def make_extension_test(length, budget, cap, threshold):
    @cache
    def covered(remaining, slots):
        if threshold(remaining, slots) <= length:
            return True
        if slots == 0:
            return False
        for d in divisors(remaining):
            if not covered(remaining // d, slots - 1):
                continue
            if length // d > budget - slots:
                return True
            smaller = forced_residual(length, d, remaining, cap)
            if smaller < remaining and covered(smaller, slots):
                return True
        return False
    return covered


def demand_upper(rows, fixed, n):
    """Cap each prime's demand over n-subsets of rows containing all fixed rows."""
    optional = {}
    mandatory = {}
    for a in rows:
        for p, exponent in factorization(a):
            if a in fixed:
                mandatory[p] = mandatory.get(p, 0) + exponent
            else:
                optional.setdefault(p, []).append(exponent)
    remaining = n - len(fixed)
    return {p: mandatory.get(p, 0)
            + sum(sorted(optional.get(p, ()), reverse=True)[:remaining])
            for p in optional.keys() | mandatory.keys()}


def top_valuations_cover(length, demand, budget):
    # Choose, for each p, sites with the largest p-valuations and take the union.
    used = 0
    for p, required in demand.items():
        counts = []
        quotient = length // p
        while quotient:
            counts.append(quotient)
            quotient //= p
        low, high = 0, budget - used
        if sum(min(high, c) for c in counts) < required:
            return False
        while low < high:
            middle = (low + high) // 2
            if sum(min(middle, c) for c in counts) >= required:
                high = middle
            else:
                low = middle + 1
        used += low
    return True


def check_size(n, previous):
    budget = previous + 2
    limit = budget ** 3
    threshold = make_basic_threshold(budget)
    counters = dict(screened_lengths=0, valuation_covers=0,
                    eliminated_mandatory_row=0, split_covers=0, insufficient_rows=0,
                    pruning_rounds=0, branching_nodes=0)
    trace = hashlib.sha256()
    failures = []
    active = {}
    for maximum in smooth_numbers(prime_list(previous), limit - 1):
        if maximum == 1:
            continue
        expiry = threshold(maximum, 2)
        if expiry <= maximum:
            continue
        # A row a is initially hard precisely for lengths a <= M < expiry(a).
        active = {a: end for a, end in active.items() if end > maximum}
        active[maximum] = expiry
        if maximum <= budget or len(active) < n:
            continue
        counters["screened_lengths"] += 1
        def certify_pool(rows, fixed):
            while True:
                if len(rows) < n:
                    return "insufficient_rows"
                cap = demand_upper(rows, fixed, n)
                if top_valuations_cover(maximum, cap, budget):
                    return "valuation_covers"
                test = make_extension_test(maximum, budget, cap, threshold)
                next_rows = [a for a in rows if not test(a, 2)]
                test.cache_clear()
                counters["pruning_rounds"] += 1
                if not fixed.issubset(next_rows):
                    return "eliminated_mandatory_row"
                if len(next_rows) != len(rows):
                    rows = next_rows
                    continue
                if len(fixed) == n or len(rows) == n:
                    failures.append({"M": maximum, "remaining_rows": rows,
                                     "mandatory_rows": sorted(fixed)})
                    return "unresolved"
                # The two subfamilies partition all sources in the current pool.
                # High-exponent rows often account for radically different caps.
                optional = [a for a in rows if a not in fixed]
                pivot = max(optional, key=lambda a:
                            max((e for _, e in factorization(a)), default=0))
                counters["branching_nodes"] += 1
                if certify_pool([a for a in rows if a != pivot], fixed) == "unresolved":
                    return "unresolved"
                if certify_pool(rows, fixed | {pivot}) == "unresolved":
                    return "unresolved"
                return "split_covers"

        reason = certify_pool(list(active), {maximum})
        if reason != "unresolved":
            counters[reason] += 1
        trace.update(f"{maximum}:{reason}\n".encode("ascii"))
        if failures:
            break
    threshold.cache_clear()
    return dict(n=n, previous_bound=previous, new_bound=budget,
                cutoff_exclusive=limit, **counters,
                certificate_trace_sha256=trace.hexdigest(), unresolved=failures)


def self_test():
    # Verify the arithmetic for the triple-prime family in finite-lifting.md.
    # Its size and the per-prime demand follow from distinctness of the triples.
    band = [p for p in prime_list(20000) if p >= 10000]
    maximum = math.prod(band[-3:])
    count = math.comb(len(band), 3)
    demand = math.comb(len(band) - 1, 2)
    q_upper = maximum // math.prod(band[:2])
    saturation_upper = q_upper + factorial_valuation(q_upper, band[0])
    top_site_cost = len(band) * (demand - 80009)
    if (len(band), count, demand, maximum) != (1033, 183183956, 531996, 7992402219811):
        raise AssertionError("triple-prime obstruction data")
    if not (q_upper <= 80000 and saturation_upper < demand - 1 and top_site_cost > 2 * count):
        raise AssertionError("triple-prime obstruction inequalities")

    # A real obstructed one-slot extension: A={2,3,6}, I={1,...,6}, C={6}.
    # The missing factor 6 requires two further sites.
    for slots, expected in [(1, False), (2, True)]:
        budget = 1 + slots
        test = make_extension_test(6, budget, {2: 2, 3: 2},
                                   make_basic_threshold(budget))
        if test(6, slots) != expected:
            raise AssertionError("one-slot rejection or two-slot acceptance failed")

    # Independent brute check: for each baseline of <=2 sites in small
    # translated intervals, start with the true residual and verify every
    # certified 1- or 2-site extension by testing actual subsets.
    checked = 0
    for size in range(4, 8):
        for source in itertools.combinations(range(2, size + 1), 3):
            target = math.prod(source)
            cap = dict(factorization(target))
            for offset in (0, 1, size + 1):
                interval = tuple(range(offset + 1, offset + size + 1))
                for base in itertools.combinations(interval, 2):
                    base_product = math.prod(base)
                    residual = target // math.gcd(target, base_product)
                    if residual > size:
                        continue
                    available = [b for b in interval if b not in base]
                    for slots in (1, 2):
                        test = make_extension_test(
                            size, len(base) + slots, cap,
                            make_basic_threshold(len(base) + slots))
                        if test(residual, slots):
                            possible = any(base_product * math.prod(extra) % target == 0
                                           for extra in itertools.combinations(available, slots))
                            if not possible:
                                raise AssertionError((source, interval, base, slots))
                            checked += 1
    return checked


def compact_record(report):
    fields = ("n", "previous_bound", "new_bound", "screened_lengths",
              "valuation_covers", "eliminated_mandatory_row", "insufficient_rows",
              "split_covers", "pruning_rounds", "branching_nodes",
              "certificate_trace_sha256")
    lines = [report["antecedent"],
             f"brute-force positive controls: {report['positive_bruteforce_controls']}",
             "\t".join(fields + ("unresolved_count",))]
    for row in report["rows"]:
        cells = [str(row[field]) for field in fields]
        cells.append(str(len(row["unresolved"])))
        lines.append("\t".join(cells))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=20)
    parser.add_argument("--base-n", type=int, default=9)
    parser.add_argument("--base-bound", type=int, default=13)
    parser.add_argument("--output", type=Path, help="Full JSON report")
    parser.add_argument("--tsv", type=Path, help="Compact per-size replay record")
    args = parser.parse_args()
    if args.base_n < 1 or args.base_bound < 1 or args.max_n <= args.base_n:
        parser.error("choose a positive starting pair and max-n strictly above base-n")
    report = {"antecedent": f"g({args.base_n}) <= {args.base_bound}",
              "positive_bruteforce_controls": self_test(), "rows": []}
    previous = args.base_bound
    for n in range(args.base_n + 1, args.max_n + 1):
        row = check_size(n, previous)
        previous = row["new_bound"]
        report["rows"].append(row)
        print(f"n={n} budget={row['new_bound']} "
              f"screened={row['screened_lengths']} unresolved={len(row['unresolved'])}",
              file=sys.stderr, flush=True)
        if row["unresolved"]:
            break
    if args.tsv:
        args.tsv.write_text(compact_record(report), encoding="utf-8")
    serialized = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.write_text(serialized, encoding="utf-8")
    else:
        print(serialized, end="")
    return int(bool(report["rows"][-1]["unresolved"]))


if __name__ == "__main__":
    raise SystemExit(main())
