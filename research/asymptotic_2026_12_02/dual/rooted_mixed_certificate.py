"""Independent exact arithmetic for the two RootedMixedFull grids."""

import re
from fractions import Fraction
from pathlib import Path

SCALE = 10**6
LIMIT = Fraction(127, 50)
lean_source = Path(__file__).with_name("RootedMixedFull.lean").read_text()
pair_table = lean_source.split("def tripleCaps")[0]
pairs = [
    (Fraction(cut, SCALE), Fraction(mass, SCALE))
    for cut, mass in (
        (int(left), int(right))
        for left, right in re.findall(r"\((\d+), (\d+)\)", pair_table)
    )
]
triple_table = re.search(
    r"def tripleCaps : Array Nat := #\[([^]]*)\]", lean_source
)[1]
triple_cutoffs = [Fraction(int(cut), SCALE) for cut in triple_table.split(",")]


def denominator(s):
    cumulative = [Fraction(0)] + [max(s - cut, 0) for cut in triple_cutoffs]
    masses = [Fraction(0)] + [end - start for start, end in zip(
        cumulative, cumulative[1:]
    )]
    triples = sum(
        masses[i] * masses[j] * masses[k]
        for i in range(1, 11)
        for j in range(1, 11)
        for k in range(1, 11)
        if i + j + k <= 12
    )
    return (
        1 + s
        + (s - Fraction(693148, SCALE)) ** 2 / 2
        + sum(max(s - cut, 0) * mass for cut, mass in pairs)
        + triples / 6
    )


def complement(lower, upper):
    quartic = 1 - 2 * upper / 3 + lower**2 / 6 - upper**4 / 72
    cubic = (
        1 - 2 * upper / 3 + lower**2 / 6
        - upper**3 / 90 - upper**4 / 360
    )
    bounded = (
        1 - upper / 2 + lower**2 / 12
        - upper**4 / 720 - (LIMIT - lower) / 6
    )
    return max(quartic, cubic, bounded)


early_deficit = max(
    1 / denominator(lower) - complement(lower + step, lower + step)
    for step in (Fraction(1, 2000),)
    for lower in (Fraction(24, 25) + i * step for i in range(680))
)
late_deficit = max(
    1 / denominator(lower) - complement(lower, lower + step)
    for step in (Fraction(1, 500),)
    for lower in (Fraction(13, 10) + i * step for i in range(620))
)
assert early_deficit < 0
assert late_deficit < Fraction(1, 56)
print("Early maximum deficit", float(early_deficit))
print("Late maximum deficit", float(late_deficit))
