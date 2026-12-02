"""Exact replay of the interpolation and sampling comparison."""

from fractions import Fraction
from math import comb, factorial


def reciprocal_interpolant_loss(R, r, N, s):
    if s > r:
        return Fraction(1), R-r+1
    nodes = r-s+1
    q = R-r+(nodes % 2)
    L = s+q
    if N >= L:
        return Fraction(), q+1
    if L > R:
        return Fraction(1), q+1
    h, k = L-N, s-1
    integration = sum(
        Fraction(comb(h+a-1, a)*k*factorial(L-k)*factorial(k+a-1),
                 factorial(L+a))
        for a in range(R-L+1)
    )
    return 1-comb(N,k)*integration, q+1


def sampling_probability(R, N, sample, hits):
    return Fraction(sum(
        comb(N, h)*comb(R-N, sample-h)
        for h in range(max(hits, sample-(R-N)), min(N, sample)+1)
    ), comb(R,sample))


def main():
    cases = 0
    for R in range(2, 31):
        for r in range(2, R+1):
            for N in range(2, R+1):
                for s in range(2, N+1):
                    loss, sample = reciprocal_interpolant_loss(R, r, N, s)
                    bound = sampling_probability(R, N, R-r+2, N-s+2)
                    if loss:
                        assert loss == sampling_probability(R,N,sample,N-s+2)
                    assert 0 <= loss <= bound
                    cases += 1
    print(f'Exact interpolation/sampling comparisons passed: {cases:,}')


if __name__ == '__main__':
    main()
