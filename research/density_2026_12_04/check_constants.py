"""Check the integer enclosures of the three logarithmic tables using rational arithmetic."""

from fractions import Fraction
from pathlib import Path
import re

SOURCE = Path(__file__).with_name("verify_density.cpp")
TABLE_SCALE = 32000


def logarithm_bounds(ratio):
    x = (ratio - 1) / (ratio + 1)
    assert 0 <= x < 1
    terms = 12
    total = sum(2 * x ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    tail = 2 * x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x*x))
    return total, total + tail


def read_table(source, name):
    match = re.search(rf"\b{name}\s*=\s*\{{([^}}]+)\}}", source)
    assert match, name
    return [int(number) for number in match.group(1).split(",")]


def main():
    code = SOURCE.read_text()
    tables = {name: read_table(code, name) for name in ("capacity", "highThreshold", "prefixLoss")}
    assert all(len(table) == 24 for table in tables.values())
    for i in range(1, 25):
        prev = Fraction(48 + i - 1, 144)
        end = Fraction(48 + i, 144)
        ratios = [end / prev, 2 * (1 - prev), 2 / (3 * (1 - end))]
        for name, ratio in zip(tables, ratios):
            _, upper = logarithm_bounds(ratio)
            assert upper < Fraction(tables[name][i - 1], TABLE_SCALE), (name, i)
    _, total_upper = logarithm_bounds(Fraction(3, 2))
    assert total_upper < Fraction(12976, TABLE_SCALE)
    print("PASS: 72 separate band upper bounds and the total reciprocal capacity")


if __name__ == "__main__":
    main()
