from fractions import Fraction as Q
from random import Random
from math import comb

from rank_permutation_hinge import bits, proper_submasks, psi_at_nodes


def kernel(s, r, n):
    start = s+1 if (r-s)%2 == 0 else s+2
    return psi_at_nodes(s-1, tuple(range(start, r+1)), n)


def main():
    count = 0
    for r in range(12, 31):
        for s in range(2, r+1):
            for n in range(s, 51):
                phi = Q(1, comb(n,s-1))
                psi = kernel(s,r,n)
                assert psi <= phi
                if n <= r:
                    if n == s and (r-s)%2 == 0:
                        loss = Q(n*(n-1),r*(r-1))
                    elif n == s:
                        loss = Q(n*(n-1)*(3*r-2*n-2),r*(r-1)*(r-2))
                    elif n == s+1 and (r-s)%2:
                        loss = Q(n*(n-1)*(n-2),r*(r-1)*(r-2))
                    else:
                        loss = 0
                    assert psi == phi*(1-loss) and 0 <= psi
                count += 1

    rng = Random(708)
    for _ in range(20):
        n = rng.randrange(4,11)
        r = rng.randrange(12,17)
        prices = [Q(rng.randrange(11),10) for _ in range(n)]
        loads = [sum((prices[bit.bit_length()-1] for bit in bits(mask)),Q(0))
                  for mask in range(1<<n)]
        f = [max(Q(0),w-1) for w in loads]
        coeffs = [Q(0)]*(1<<n)
        for mask in range(1,1<<n):
            s = mask.bit_count()
            if s < 2:
                continue
            diffs = (f[mask]-f[mask^a]-f[mask^b]+f[mask^a^b]
                     for a in bits(mask) for b in bits(mask) if a != b)
            coeffs[mask] = sum(diffs,Q(0))/(s*(s-1))
            assert 0 <= coeffs[mask]
        for mask in range(1,1<<n):
            size = mask.bit_count()
            g = sum((sub.bit_count()*coeffs[sub]*kernel(sub.bit_count(),r,size)
                     for sub in (mask,*proper_submasks(mask))
                     if 2 <= sub.bit_count() <= r),Q(0))
            assert g <= f[mask]
            if size <= r:
                assert max(0,loads[mask]-2) <= g
            count += 1
    print(f"Second-rank exact checks passed for {count} kernel entries and masks.")


if __name__ == "__main__":
    main()
