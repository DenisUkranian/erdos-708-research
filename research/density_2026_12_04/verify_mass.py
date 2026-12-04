"""Exact rational checks for the weighted reciprocal mass threshold 63/50."""

from fractions import Fraction as Q
from math import factorial


GRID = 10_000
SCALE = 10**12
T = Q(63, 50)
BASELINE = Q(15, 1000)
DIAGONAL = Q(5, 1000)
TARGET = 1 + Q(1, 20_000)


def dickman_lower_grid():
    values = [SCALE] * (GRID + 1)
    preceding_sum = (GRID - 1) * SCALE
    for index in range(GRID + 1, 4 * GRID + 1):
        values.append(preceding_sum // (index - 1))
        preceding_sum += values[index] - values[index - GRID + 1]
    return values


def exp_upper(x):
    partial_sum = sum(x**k / factorial(k) for k in range(21))
    return partial_sum + x**21 / factorial(21) / (1 - x / 22)


def lower_at(log_argument, values):
    upper_index = GRID * exp_upper(log_argument)
    index = -(-upper_index.numerator // upper_index.denominator)
    return Q(values[index], SCALE)


def check():
    values = dickman_lower_grid()
    endpoints = [0, 97, 100, 103, 106, 109, 126]
    lower_millis = [100, 86, 73, 61, 51, 15]
    log_two_upper = Q(694, 1000)
    assert sum(log_two_upper**k / factorial(k) for k in range(7)) > 2
    assert T - (1 - BASELINE) * (T*T - DIAGONAL) / 6 > TARGET

    for left, right, lower in zip(endpoints, endpoints[1:], lower_millis):
        x, y, dickman = Q(left, 100), Q(right, 100), Q(lower, 1000)
        assert lower_at(y, values) >= dickman
        large_pair_gain = (T - y)**2 * (dickman - BASELINE)
        small_pair_mass = max(0, max(0, x - log_two_upper)**2 - DIAGONAL)
        avoidance_gain = max(0, 1 - T + (1 - T / 3) * (x*x - DIAGONAL) / 2 - BASELINE)
        cap_bound = T - (1 - BASELINE) * T*T / 6
        cap_bound += (large_pair_gain + small_pair_mass * avoidance_gain) / 6
        assert cap_bound > TARGET
        print(f'[{x}, {y}]   guaranteed excess above 1 = {cap_bound - 1}')


if __name__ == '__main__':
    check()
