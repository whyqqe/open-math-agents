"""Verify the finite prime bounds using Python 3 and the accompanying JSON file."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod, factorial
from pathlib import Path
import json


def require(condition):
    if not condition:
        raise ValueError("Certificate verification failed")


data = json.loads(Path(__file__).with_name("certificate.json").read_text("ascii"))


@lru_cache(None)
def check_prime(p):
    if p == 2:
        return
    require(p > 2 and p % 2 == 1)
    a, factors = data["pratt"][str(p)]
    require(all(2 <= q < p and e >= 1 for q, e in factors))
    require(prod(q**e for q, e in factors) == p - 1)
    require(pow(a, p - 1, p) == 1)
    for q, _ in factors:
        check_prime(q)
        require(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1)


def composite(v):
    if v % 2 == 0:
        return v > 2
    return any(v % d == 0 for d in range(3, isqrt(v) + 1, 2))


def proth(k, m, a):
    require(k > 0 and k % 2 == 1 and k < 2**m)
    p = (k << m) + 1
    require(pow(a, (p - 1) // 2, p) == p - 1)
    return p


require(len(data["early"]) == 129 and len(data["proth"]) == 1571)
upper = lower = 2
for n, (u, l) in enumerate(data["early"], start=1):
    check_prime(u)
    check_prime(l)
    require(u > 2 * upper and l < 2 * lower)
    if n <= 45:
        require(all(composite(v) for v in range(2 * upper + 1, u)))
        require(all(composite(v) for v in range(l + 1, 2 * lower)))
    upper, lower = u, l
    if n == 45:
        require((upper, lower) == (110477914016779, 21390440900033))
        require(Fraction(upper, lower) > Fraction("5.1648264"))

for n, (ku, au, kl, al) in enumerate(data["proth"], start=130):
    u, l = proth(ku, n - 60, au), proth(kl, n - 60, al)
    require(u > 2 * upper and l < 2 * lower)
    upper, lower = u, l

require(lower > 2**1699)
require(Fraction(upper, lower) < Fraction("5.16482641"))
print("Index 45: exact ratio 110477914016779 / 21390440900033")
print("Index 1700: upper ratio bounded by", upper, "/", lower)

# Rational arithmetic checks for conservative constants used in the tail.
require(60**200 > 2700**103 and Fraction("51.96")**2 < 2700)
s = Fraction("0.8274") * Fraction("51.96")
exp_lower = sum(s**i / factorial(i) for i in range(101))
require(Fraction("9.4") * 2700 * 60 / exp_lower < Fraction(4, 10**13))
eps_sum = 2300 * Fraction(16, 10**13) + Fraction(4, 10**13) * (1 + Fraction(4000, 7))
require(Fraction("4.02") * eps_sum < Fraction(16, 10**9))
require(Fraction("5.16482641") / (1 - Fraction(16, 10**9)) < Fraction("5.1648265"))
print("Verified the finite certificate and the rational tail checks.")
