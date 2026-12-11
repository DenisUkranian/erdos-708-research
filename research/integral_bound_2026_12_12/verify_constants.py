"""Exact rational checks for EP708_Integral_Bound.tex. Python 3.9+."""
from fractions import Fraction as Q


def require(condition):
    if not condition:
        raise ArithmeticError("inequality failed")


def log_bounds(x, terms=120):
    """Two rational bounds on log(x) via the positive atanh series."""
    x = Q(x)
    require(x >= 1)
    t = (x - 1) / (x + 1)
    partial = sum(2 * t**(2*j+1) / (2*j+1) for j in range(terms))
    upper = partial + 2*t**(2*terms+1) / ((2*terms+1)*(1-t*t))
    return partial, upper


# Introductory example for the exact-cardinality reading
primes = (29, 31, 37, 41)
require(all(all(p % t for t in range(2, p)) for p in primes))
require(len({p*q for p in primes for q in primes}) == 10)
require(41**2 == 2*840+1 and 29**2 > 840 and 1+20-8 > 11)
# Main argument
for a, b, c in [(208,100,2), (319,100,3), (431,100,4),
                (49,2,20), (49,3,14), (49,5,8), (49,7,6)]:
    require(a**19 > b**19 * c**20)
A, B, C = map(Q, ["2.08", "3.19", "4.31"])
require(B**3 < 49 and A*C**2 < 49 and A**4 < 49)
require(2**20 > (A*49)**2 and A*C < 9 and A**2 < 5)
require(2**11 <= 2401 and 3**7 <= 2401)
require(2**100 < 2401**9)  # 2 log_M 2 < 0.18 and 2 log_M 4 < 0.36
require(max(Q(3,21),Q(1,21)+Q(1,15),Q(1,9),Q(1,7)) <= Q(1,6))
print("Cardinality, exponent bounds, residual sizes and strict inequalities passed.")

# Appendix A. The input prime estimates are the cited Rosser--Schoenfeld bounds.
log2lo, log2hi = log_bounds(2)
require(2_000_000 >= 2**20*Q(3,2) and 20*log2lo+log_bounds(Q(3,2))[0]>14)
require(Q("0.262")+Q(1,2*14**2)+Q("0.79") < Q("1.06"))
require(1+Q(3,28) < Q("1.108"))
D = 14-log2hi
require(7/D*(1+Q(3,2)/D) < Q("0.586"))
require(1-Q("0.586")/14 > Q("0.957") and 1-Q("1.108")/14 > Q("0.92"))
for rho, goal, needed in [(Q("0.957"),Q("0.919"),Q("0.901")),
                          (Q("0.92"),Q("0.793"),Q("0.608"))]:
    require(rho > log2hi and goal > needed)
    require(log_bounds(14*rho/goal)[0] >
            log2hi*(log_bounds(14)[1] + Q("1.06"))/rho)
print("Analytic endpoint comparisons passed using rational logarithm enclosures.")

