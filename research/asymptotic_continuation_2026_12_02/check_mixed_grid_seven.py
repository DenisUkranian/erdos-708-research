"""Replay the source inequalities using integer numerators."""

from functools import lru_cache
from itertools import combinations, product
from math import lcm


COEFFICIENT_DENOMINATOR = 13_680
# alpha, beta, c, f, g, h multiplied by COEFFICIENT_DENOMINATOR.
ROWS = (
    (4560, 912, 4104, 912, 912, 0),
    (6840, 2736, 2684, 411, 140, 260),
    (6840, 2280, 2846, 356, 593, 137),
    (6840, 2460, 2655, 332, 1133, 104),
    (6840, 2280, 0, 0, 0, 0),
)


def complete(n):
    return tuple(combinations(range(n), 2))


star = ((0, 1), (0, 2), (0, 3))
SHAPES = (
    ((0, 1, 1), ((), (), ())),
    ((0, 1, 2), ((), (), ())),
    ((0, 1, 2), ((), (), complete(2))),
    ((0, 1, 2, 2), ((), (), complete(2), complete(2))),
    *(
        ((0, 1, 2, 3), ((), (), a, b))
        for a in ((), complete(2))
        for b in ((), complete(2), ((0, 1), (0, 2)), complete(3))
    ),
    (
        (0, 1, 2, 3, 4),
        ((), (), complete(2), ((0, 1), (0, 2)), star),
    ),
    (
        (0, 1, 2, 3, 4),
        ((), (), complete(2), complete(3), star),
    ),
    *(
        ((0, 1, 2, 3, 4), ((), (), complete(2), complete(3),
                            complete(3) + tuple((i, 3) for i in range(m))))
        for m in range(4)
    ),
    *(
        ((0, 1, 2, 3, 4, 5), ((), (), complete(2), complete(3), complete(4),
                               edges))
        for edges in (complete(5)[:-1], complete(5))
    ),
)


def row_index(t, den):
    if 3*t < den:
        return 0
    if 2*t < den:
        return 1
    if 20*t < 13*den:
        return 2
    if 5*t <= 4*den:
        return 3
    return 4


@lru_cache(maxsize=None)
def rooted(den, quotient_scale, t, predecessor_weights, eligible):
    """Return the numerator over 13680 * den * quotient_scale."""
    if t == 0:
        return 0
    alpha, beta, c, f, g, h = ROWS[row_index(t, den)]
    extremal = [min(t, 2*max(0, w+t-den)) for w in predecessor_weights]
    E = sum(extremal)
    answer = alpha * E * quotient_scale
    answer -= beta * sum(ei*ej for ei, ej in combinations(extremal, 2)) * (
        quotient_scale // t
    )
    v = {}
    for i, j in eligible:
        z = min(t, max(0, predecessor_weights[i]+predecessor_weights[j]+t-den))
        v[i, j] = max(0, z-extremal[i]-extremal[j])
        answer += (c-f*(len(predecessor_weights)-2))*v[i, j]*quotient_scale
        answer -= g*v[i, j]*(E-extremal[i]-extremal[j])*(quotient_scale//t)
    if h:
        for left, right in combinations(eligible, 2):
            common = set(left) & set(right)
            if common and v[left] and v[right]:
                spare = t-extremal[common.pop()]
                assert spare > 0
                answer -= h*v[left]*v[right]*(quotient_scale//spare)
    return answer


def check():
    cases = 0
    for den in range(1, 7):
        quotient_scale = lcm(*range(1, den+1))
        weight_scale = COEFFICIENT_DENOMINATOR*quotient_scale
        for counts, edges in SHAPES:
            for weights in product(range(den+1), repeat=len(counts)):
                excess = sum(weights)-2*den
                if excess <= 0:
                    continue
                charge = sum(
                    rooted(den, quotient_scale, weights[j], weights[:n], eligible)
                    for j, (n, eligible) in enumerate(zip(counts, edges))
                )
                assert charge >= excess*weight_scale, (den, counts, edges, weights)
                cases += 1
        rooted.cache_clear()
    print(f"Mixed rank-seven source cases passed: {cases:,}")


if __name__ == '__main__':
    check()
