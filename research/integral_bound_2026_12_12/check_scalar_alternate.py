"""Second check of Appendix A by updating T one integer at a time.
No use of the Omega prefix sum in verify_scalar.py.
"""
from array import array
from bisect import bisect_right
from math import isqrt

bound = 2_000_000
least = array('I', range(bound+1))
for p in range(2,isqrt(bound)+1):
    if least[p] == p:
        for m in range(p*p,bound+1,p):
            if least[m] == m:
                least[m] = p
primes = [v for v in range(2,bound+1) if least[v] == v]

T = 0
b = 0
count = 0
minimum = (10**20,0)
for N in range(2, bound+1):
    # T counts valuations below N at the first b primes. Firstly add N-1
    # for the previous cutoff, then include all powers of newly admitted primes.
    v = N-1
    while v > 1 and b and least[v] <= primes[b-1]:
        T += 1
        v //= least[v]
    new_b = bisect_right(primes,N//3)+2
    for i in range(b,new_b):
        p = primes[i]
        q = p
        while q < N:
            T += (N-1)//q
            q *= p
    b = new_b
    if N < 9:
        continue
    R = N-b
    excess64 = max(((k+2)*R-T)*(64//(2**(k+1))) for k in range(1,6))
    excess64 -= 64*(bisect_right(primes,N)-b)
    excess64 -= 32*max(0,bisect_right(primes,N//2)-b)
    if excess64 < 0:
        raise ArithmeticError((N,T,b,excess64))
    count += 1
    minimum = min(minimum,(excess64,N))
if count != 1999992 or minimum != (16,13):
    raise ArithmeticError((count,minimum))
print("Incremental check passed for",count,"lengths. First minimum (64 x margin, N)",minimum)
