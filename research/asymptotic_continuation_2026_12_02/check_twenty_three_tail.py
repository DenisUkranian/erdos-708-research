from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random


def logarithm_bounds(ratio):
    z = (ratio - 1) / (ratio + 1)
    lower = 2 * sum(z ** j / j for j in range(1, 32, 2))
    return lower, lower + 2 * z ** 33 / (33 * (1 - z * z))


def rounded_bounds():
    bins = []
    for lower in range(23, 50):
        upper = lower + 1
        lo_mass = logarithm_bounds(Q(upper, lower))[0]
        hi_rest = logarithm_bounds(Q(50, upper))[1]
        down = (lo_mass * 100000).__floor__()
        up = (hi_rest * 100000).__ceil__()
        bins.append((Q(down, 100000), Q(up, 100000)))
    return bins


def twice_triples(s, bins):
    masses = [min(lo, max(Q(0), s - hi)) for lo, hi in bins]
    total = Q(0)
    for i, j, k in combinations_with_replacement(range(27), 3):
        if i + j + k > 28 or not masses[i] or not masses[j] or not masses[k]:
            continue
        multiplicity = 1 if i == k else 3 if i == j or j == k else 6
        total += multiplicity * masses[i] * masses[j] * masses[k]
    return total / 3


def low(x):
    return Q(568, 1000) + Q(1493, 10000)*x + Q(646, 10000)*x*x + Q(258, 10000)*x*x*x


def high(x):
    return Q(7123, 10000) + x/4 + x*x/8 + x*x*x/16


def grid():
    bins = rounded_bounds()
    checked = 0
    skipped = 0
    minimum = Q(1)
    for i in range(311):
        left = Q(i, 400)
        right = min(Q(i+1, 400), Q(777, 1000))
        triple = twice_triples(left, bins) / right
        v = min(Q(516, 1000), Q(777, 1000) - left)
        for j in range(200):
            r0, r1 = Q(j, 200), Q(j+1, 200)
            if left*r0 > Q(372, 1000) or left*(1-r1) > Q(406, 1000):
                skipped += 1
                continue
            bound = r0*low(left*r0) + (1-r1)*high(left*(1-r1)) - right
            bound -= (v+r0*(v*v-v))/2 + (Q(777, 1000)-left)**2/2 + Q(17, 1000)
            bound += max(left**2*r0**3/3, triple)
            bound -= r1*min(right*r1, Q(3, 10))**3/8
            assert bound >= Q(1, 250), (i, j, bound)
            minimum = min(bound, minimum)
            checked += 1
    return checked, skipped, minimum


def masks():
    rng = Random(708)
    checked = 0
    for trial in range(768):
        n = 5 + trial % 5
        costs = sorted(rng.randint(24, 90) for _ in range(n))
        prices = [rng.randint(0, 20) for _ in costs]
        threshold = rng.randint(0, 20)
        good = {i for i in range(n) if prices[i] > threshold}
        cheap = {i for i in good if costs[i] <= 50}
        low_good = {i for i in cheap if 3*costs[i] <= 100}
        non_good = set(range(n)) - good
        edges = {
            (i, j) for i, j in combinations(sorted(non_good), 2)
            if costs[i] + 2*costs[j] <= 100 and prices[i]+prices[j] > threshold
        }
        vertices = {i for edge in edges for i in edge}
        for mask in range(1 << n):
            row = {i for i in range(n) if mask & (1 << i)}
            weight = sum(prices[i] for i in row)
            row_edges = [edge for edge in edges if set(edge) <= row]
            penalty = 0
            for a, b, c in combinations(sorted(row & non_good), 3):
                if costs[a]+costs[b]+costs[c] > 100:
                    continue
                count = sum(edge in edges for edge in ((a,b),(a,c),(b,c)))
                penalty += count - int(prices[a]+prices[b]+prices[c] > 20+threshold)
            k = len(row & cheap)
            # Work in doubled integer units for the cross terms.
            target = 2*(k-comb(k,2)+len(row_edges)-penalty)
            target -= 2*len(row & low_good)*len(row_edges)
            target -= len(row & (cheap-low_good))*len(row & vertices)
            assert target <= 2*int(weight > threshold), (costs, prices, threshold, row)
            if sum(costs[i] for i in row) <= 100:
                kg = len(row & good)
                source = comb(kg,2)-2*comb(kg,3)+3*comb(kg,4)
                if len(row) == 3 and kg <= 1 and weight > 20+threshold:
                    source += 1
                if len(row) == 4 and weight > 20+threshold:
                    source += 1
                assert int(weight > 20+threshold) <= source
            checked += 1
    return checked


if __name__ == "__main__":
    verified, omitted, minimum = grid()
    print("Rational cells verified:", verified, "outside range:", omitted)
    print("Exact minimum:", minimum)
    print("Integer-cost masks checked:", masks())
