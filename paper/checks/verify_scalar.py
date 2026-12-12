"""Exact finite portion of the shifted weight lemma. Python 3, standard library."""
from array import array
from fractions import Fraction as Q
from math import isqrt

def require(b):
    if not b:
        raise ArithmeticError("certificate failed")

limit = 2_000_000
prime = bytearray([1]) * (limit+1)
prime[:2] = bytes(2)
for i in range(2, isqrt(limit)+1):
    if prime[i]:
        prime[i*i::i] = bytes(1 + (limit-i*i)//i)
om = bytearray(limit+1)
for p in range(2, limit+1):
    if not prime[p]:
        continue
    q = p
    while q <= limit:
        for m in range(q,limit+1,q):
            om[m] += 1
        q *= p
pi = array('L',[0])
acc = array('L',[0])
for i in range(1,limit+1):
    pi.append(pi[-1]+prime[i])
    acc.append(acc[-1]+om[i])
worst = None
skipped = 0
for N in range(9,limit+1):
    b = pi[N//3]+2
    if b > pi[N]:
        skipped += 1
        continue
    sites = N-b
    # Sum Omega_{first b primes} over [1,N-1].
    T = acc[N-1]-max(0,pi[N-1]-b)-max(0,pi[(N-1)//2]-b)
    twice = 2*(pi[N]-b)+max(0,pi[N//2]-b)
    excess = max(((k+2)*sites-T)*2**(5-k) for k in range(1,6)) - 32*twice
    if excess < 0:
        raise ArithmeticError((N,b,T,twice,excess))
    if worst is None or excess < worst[0]:
        worst = (excess,N)
print("N from 9 through",limit,"checked",limit-8-skipped,"vacuous",skipped)
print("Minimum margin times 64 and first N attaining it",worst)
require(sum(Q(1,p*(p-1)) for p in range(2,101) if prime[p])+Q(1,100) < Q(79,100))
