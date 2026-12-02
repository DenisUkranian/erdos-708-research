#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial
import random

L = Q(127, 50)
exp_upper = sum(L**k / factorial(k) for k in range(13)) + (
    L**13 / factorial(13)) / (1-L/14)
assert exp_upper < 14
gap = 1/(28*(L+1)) - 2*(2**15+1)*L**13/factorial(15)
assert gap > 0
assert L**2 < 2*(L+1)
print(f'Exact polynomial budget margin {gap}')
gap18 = Q(3,4)/(14*4*(2*L)**2)-2*(2**18+1)*L**16/factorial(18)
assert gap18 > 0
print(f'Exact two-label polynomial budget margin {gap18}')

def subsets(mask):
    bits = [1 << i for i in range(mask.bit_length()) if mask >> i & 1]
    return [sum(xs) for d in range(len(bits)+1) for xs in combinations(bits,d)]

rng = random.Random(708)
for n in range(1, 9):
    mask = (1 << n)-1
    for _ in range(15):
        values = [Q(rng.randrange(6),5) for _ in range(1 << n)]
        for cutoff in range(1,n+2):
            direct = sum(
                (-1)**(edge.bit_count()-part.bit_count()) * values[part]
                for edge in subsets(mask) if edge.bit_count() < cutoff
                for part in subsets(edge)
            )
            if n < cutoff:
                assert direct == values[mask]
                continue
            by_rank = sum(
                (-1)**(cutoff-1-part.bit_count()) *
                comb(n-part.bit_count()-1,cutoff-1-part.bit_count()) *
                values[part]
                for part in subsets(mask) if part.bit_count() < cutoff
            )
            assert direct == by_rank
            scale = comb(n,cutoff)
            assert direct - 2**(cutoff-1)*scale <= values[mask]
            assert values[mask] <= direct + (2**(cutoff-1)+1)*scale
print('Independent rational Möbius checks passed.')
