"""Check the upper Riemann bound on the threshold using exact arithmetic."""
from fractions import Fraction


def check_threshold():
    subdivisions = 4096
    scale = 10**8
    upper_sum = 0
    for index in range(subdivisions):
        point = Fraction(index, subdivisions)
        ratio = (1 - point) / (3 - point)
        half_log_upper = sum(ratio**(2 * j + 1) / (2 * j + 1) for j in range(4))
        half_log_upper += ratio**9 / (9 * (1 - ratio**2))
        scaled = scale * half_log_upper / (1 + point)
        upper_sum += (scaled.numerator + scaled.denominator - 1) // scaled.denominator
    upper = Fraction(upper_sum, subdivisions * scale)
    if not upper < Fraction(1473, 10000):
        raise RuntimeError(f"Could not certify the proposed density bound: {upper}")
    print(f"{upper} < 1473/10000")


if __name__ == "__main__":
    check_threshold()
