"""Exact checks for An integral bound for Erdős Problem 708 (Python 3.9+).

Appendix A uses two independent sieves and computations of T. Appendix B
uses the cofactor Hall verifier from this project's revision 3e5fc2ac.
The analytic checks assume the Rosser–Schoenfeld bounds cited in the paper.
"""

from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt, lcm


LIMIT = 2_000_000


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def scalar():
    """Appendix A, (A.2). Sum prime factors with multiplicity below N."""
    prime = bytearray([1]) * (LIMIT + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(LIMIT) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(1 + (LIMIT - p*p) // p)
    omega = bytearray(LIMIT + 1)
    for p in range(2, LIMIT + 1):
        if prime[p]:
            q = p
            while q <= LIMIT:
                for m in range(q, LIMIT + 1, q):
                    omega[m] += 1
                q *= p

    pi = array("L", [0])
    acc = array("L", [0])
    for i in range(1, LIMIT + 1):
        pi.append(pi[-1] + prime[i])
        acc.append(acc[-1] + omega[i])

    worst = None
    count = 0
    for N in range(9, LIMIT + 1):
        b = pi[N // 3] + 2
        if b > pi[N]:
            continue
        # Excluded primes exceed N/3. Only p and 2p can contribute.
        T = acc[N-1] - max(0, pi[N-1] - b) - max(0, pi[(N-1) // 2] - b)
        twice = 2 * (pi[N] - b) + max(0, pi[N // 2] - b)
        lhs = max(((k+2) * (N-b) - T) * 2**(5-k) for k in range(1, 6))
        excess = lhs - 32 * twice
        if excess < 0:
            raise ArithmeticError((N, b, T, twice, excess))
        if worst is None or excess < worst[0]:
            worst = (excess, N)
        count += 1

    require(count == 1_999_992 and worst == (16, 13))
    print("N from 9 through", LIMIT, "checked", count, "vacuous", LIMIT - 8 - count)
    print("Minimum margin times 64 and first N attaining it", worst)
    require(sum(Q(1, p*(p-1)) for p in range(2, 101) if prime[p]) + Q(1, 100) < Q(79, 100))


def incremental():
    """Recheck (A.2) by updating T as N and the prime cutoff increase."""
    least = array("I", range(LIMIT + 1))
    for p in range(2, isqrt(LIMIT) + 1):
        if least[p] == p:
            for m in range(p*p, LIMIT + 1, p):
                if least[m] == m:
                    least[m] = p
    primes = [v for v in range(2, LIMIT + 1) if least[v] == v]

    T = b = count = 0
    minimum = (10**20, 0)
    for N in range(2, LIMIT + 1):
        # Add N-1 for the old cutoff, then all powers of new primes.
        v = N - 1
        while v > 1 and b and least[v] <= primes[b-1]:
            T += 1
            v //= least[v]
        new_b = bisect_right(primes, N // 3) + 2
        for p in primes[b:new_b]:
            q = p
            while q < N:
                T += (N-1) // q
                q *= p
        b = new_b
        if N < 9:
            continue
        R = N - b
        excess64 = max(((k+2)*R - T) * (64 // 2**(k+1)) for k in range(1, 6))
        excess64 -= 64 * (bisect_right(primes, N) - b)
        excess64 -= 32 * max(0, bisect_right(primes, N // 2) - b)
        if excess64 < 0:
            raise ArithmeticError((N, T, b, excess64))
        count += 1
        minimum = min(minimum, (excess64, N))

    require(count == 1_999_992 and minimum == (16, 13))
    print("Incremental check passed for", count, "lengths. First minimum (64 x margin, N)", minimum)


def log_bounds(x, terms=120):
    """Two rational bounds on log(x) via the positive atanh series."""
    x = Q(x)
    require(x >= 1)
    t = (x - 1) / (x + 1)
    partial = sum(2 * t**(2*j+1) / (2*j+1) for j in range(terms))
    upper = partial + 2 * t**(2*terms+1) / ((2*terms+1) * (1-t*t))
    return partial, upper


def constants():
    """Check the opening example, main inequalities and Appendix A endpoints."""
    primes = (29, 31, 37, 41)
    require(all(all(p % t for t in range(2, p)) for p in primes))
    require(len({p*q for p in primes for q in primes}) == 10)
    require(41**2 == 2*840+1 and 29**2 > 840 and 1+20-8 > 11)

    for a, b, c in [(208, 100, 2), (319, 100, 3), (431, 100, 4),
                    (49, 2, 20), (49, 3, 14), (49, 5, 8), (49, 7, 6)]:
        require(a**19 > b**19 * c**20)
    A, B, C = map(Q, ["2.08", "3.19", "4.31"])
    require(B**3 < 49 and A*C**2 < 49 and A**4 < 49)
    require(2**20 > (A*49)**2 and A*C < 9 and A**2 < 5)
    require(2**11 <= 2401 and 3**7 <= 2401)
    require(2**100 < 2401**9)  # 2 log_M 2 < 0.18 and 2 log_M 4 < 0.36
    require(max(Q(3, 21), Q(1, 21) + Q(1, 15), Q(1, 9), Q(1, 7)) <= Q(1, 6))
    print("Cardinality, exponent bounds, residual sizes and strict inequalities passed.")

    log2lo, log2hi = log_bounds(2)
    require(LIMIT >= 2**20 * Q(3, 2) and 20*log2lo + log_bounds(Q(3, 2))[0] > 14)
    require(Q("0.262") + Q(1, 2*14**2) + Q("0.79") < Q("1.06"))
    require(1 + Q(3, 28) < Q("1.108"))
    D = 14 - log2hi
    require(7/D * (1 + Q(3, 2)/D) < Q("0.586"))
    require(1 - Q("0.586")/14 > Q("0.957") and 1 - Q("1.108")/14 > Q("0.92"))
    for rho, goal, needed in [(Q("0.957"), Q("0.919"), Q("0.901")),
                              (Q("0.92"), Q("0.793"), Q("0.608"))]:
        require(rho > log2hi and goal > needed)
        require(log_bounds(14*rho/goal)[0] > log2hi * (log_bounds(14)[1] + Q("1.06")) / rho)
    print("Analytic endpoint comparisons passed using rational logarithm enclosures.")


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


def verify_hall(length, counts):
    """Appendix B. Verify every subset of request types for all translates."""
    divisors = sorted(counts, key=lambda d: -counts[d] * 100000 // (d*d))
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
        if union_lower >= 2 + possible:
            return True
        if i == n:
            return requested == 0  # Hall checks are only for nonempty families.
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
    """Use the largest demands at hi against the shortest interval at lo."""
    passed, nodes = verify_hall(lo, all_demands(hi))
    if passed:
        print(f"PASS {lo}..{hi} nodes={nodes}", flush=True)
        yield nodes
    elif lo == hi:
        raise RuntimeError(f"Hall check unresolved at M={lo}")
    else:
        mid = (lo + hi) // 2
        yield from verify_range(lo, mid)
        yield from verify_range(mid + 1, hi)


def hall():
    blocks = []
    start = 2
    while start <= 2400:
        end = min(2400, start + max(10, start // 32))
        blocks.extend(verify_range(start, end))
        start = end + 1
    require(len(blocks) == 93 and sum(blocks) == 2_241_629)
    print("PASS all 2 <= M <= 2400")


if __name__ == "__main__":
    checks = {f.__name__: f for f in (scalar, incremental, constants, hall)}
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("check", nargs="?", choices=checks, help="Run just one check.")
    selected = parser.parse_args().check
    for name, check in checks.items():
        if selected is None or selected == name:
            check()
