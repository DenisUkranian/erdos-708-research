"""External replay of scalarBlock in ScalarLargeBlocks.lean.

The output columns give L, U and k. A zero k marks a vacuous block.
This checks the stated finite range with Python 3 integer arithmetic.
The replay itself has no status as a Lean kernel proof.
"""
from array import array
import sys


def tables(stop):
    prime = bytearray([1]) * (stop + 1)
    prime[0:2] = bytes(2)
    om = bytearray(stop + 1)
    for p in range(2, stop + 1):
        if not prime[p]:
            continue
        if p * p <= stop:
            prime[p * p::p] = bytes(1 + (stop - p * p) // p)
        power = p
        while power <= stop:
            for i in range(power, stop + 1, power):
                om[i] += 1
            power *= p
    pi = array("Q", [0])
    omega = array("Q", [0])
    for n in range(1, stop + 1):
        pi.append(pi[-1] + prime[n])
        omega.append(omega[-1] + om[n])
    return pi, omega


def line(L, U, pi, omega):
    b = pi[L // 3] + 2
    if pi[U] < b:
        return 0
    for k in range(1, 6):
        left = (omega[U] + (k + 2) * b
                + (2 ** (k + 1) - 1) * (pi[U] - b)
                + (2 ** k - 1) * max(0, pi[U // 2] - b))
        if left <= (k + 2) * L:
            return k
    return None


def blocks(stop, pi, omega):
    L = 9
    while L <= stop:
        lo, hi = L, stop + 1
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if line(L, mid, pi, omega) is None:
                hi = mid
            else:
                lo = mid
        k = line(L, lo, pi, omega)
        if k is None:
            raise ArithmeticError(f"no certificate at {L}")
        yield L, lo, k
        L = lo + 1


def verify(stop):
    pi, omega = tables(stop)
    end, count = 8, 0
    for L, U, k in blocks(stop, pi, omega):
        if L != end + 1 or U < L or U > stop or line(L, U, pi, omega) != k:
            raise ArithmeticError((L, U, k))
        print(L, U, k)
        end, count = U, count + 1
    if end != stop:
        raise ArithmeticError("incomplete block coverage")
    print(f"PASS 9 through {stop} in {count} blocks")


if __name__ == "__main__":
    stop = int(sys.argv[1]) if len(sys.argv) == 2 else 2_000_000
    if len(sys.argv) > 2 or stop < 9:
        raise SystemExit("Usage: python3 ScalarLargeBlocks.py [integer-endpoint>=9]")
    verify(stop)
