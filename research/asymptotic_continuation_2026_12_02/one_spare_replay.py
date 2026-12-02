"""Replay the rational cell certificate for the one-spare singleton lemma."""

from fractions import Fraction


F = Fraction
ZERO = F(0)
ONE = F(1)
UH = F(406, 1000)
U0 = F(134, 1000)
U1 = F(155, 1000)


def shifted_bound(delta, mass):
    capped_mass = min(ONE, mass)
    cubic = capped_mass**2 / 2 - capped_mass**3 / 6
    return capped_mass - 2 * max(ZERO, cubic - delta)


def source_bound(total_mass, low_mass):
    return (
        UH * min(ONE, total_mass)
        + U0 * shifted_bound(max(ZERO, low_mass - ONE), low_mass)
        + U1 * shifted_bound(max(ZERO, total_mass - ONE), low_mass)
    )


def target_bound(total_mass, low_mass):
    lowest_mass = max(ZERO, low_mass - UH)
    return ONE - ONE / (ONE + total_mass + low_mass**2 / 2 + lowest_mass**3 / 6)


def main():
    differences = []
    for i in range(50, 230):
        for j in range(i + 2):
            lower = target_bound(F(i, 100), F(j, 100))
            upper = source_bound(F(i + 1, 100), F(j + 1, 100))
            differences.append((lower - upper, i, j))

    least = min(differences)
    assert len(differences) == 25470
    assert least == (F(510561943703, 93612899737500), 133, 132)
    assert least[0] > ZERO
    print(f"{len(differences)} cells verified; least difference {least[0]}")


if __name__ == "__main__":
    main()
