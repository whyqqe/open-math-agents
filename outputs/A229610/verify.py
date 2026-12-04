"""Verify the adjacent primes, row starts, and limit enclosures in this directory."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json

def check(test):
    if not test:
        raise ValueError("Certificate check failed")

settings = {
    "A229607": (2, -1, 115, [303976, 4249137, 6857407, 12235210]),
    "A229609": (3, -1, 74, [431270, 636059, 3229697, 5015914]),
    "A229610": (3, 1, 74, [928655, 1447047, 2038260, 4753271]),
}
data = json.loads(Path(__file__).with_name("certificate.json").read_text("ascii"))
b, direction, N, bands = settings[data["catalog"]]
check((data["base"], data["direction"], data["index"], data["bands"]) == (b, direction, N, bands))

@lru_cache(None)
def prove_prime(p):
    if p == 2:
        return
    check(p > 2 and p % 2 == 1)
    a, factors = data["pratt"][str(p)]
    check(all(2 <= q < p and e >= 1 for q, e in factors))
    check(prod(q**e for q, e in factors) == p - 1 and pow(a, p - 1, p) == 1)
    for q, _ in factors:
        prove_prime(q)
        check(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1)

def has_composite_witness(n):
    if n % 2 == 0:
        return n > 2
    odd = n - 1
    while odd % 2 == 0:
        odd //= 2
    for a in range(2, min(n, 100)):
        x = pow(a, odd, n)
        if x == 1:
            continue
        exponent = odd
        while exponent < n - 1 and x != n - 1:
            x = x*x % n
            exponent *= 2
        if x != n - 1:
            return True
    return False

rows = data["rows"]
check(len(rows) == 4)
largest_start = max(row[0] for row in rows)
small_primes = {i for i in range(2, largest_start + 1)
                if all(i % j for j in range(2, isqrt(i) + 1))}
used = set()
h = F(18, 10**9)
for row, band in zip(rows, bands):
    check(len(row) == N+1 and row[0] == min(small_primes - used))
    check(row[-1] > largest_start and row[-1] > 2**114)
    for p in row:
        prove_prime(p)
    for p, q in zip(row, row[1:]):
        endpoint = b*p
        check((q - endpoint)*direction > 0 and q > p)
        low, high = sorted((q, endpoint))
        check(all(has_composite_witness(n) for n in range(low+1, high)))
    used.update(row)
    value = F(row[-1], b**(N+1))
    lo, hi = (value*(1-h), value) if direction < 0 else (value, value/(1-h))
    check(F(band,10**6) < lo <= hi < F(band+1,10**6))
    print(f"start {row[0]}, term at index {N} = {row[-1]}, "
          f"limit strictly between {band}/1000000 and {band+1}/1000000")

# Rational checks for the uniform tail estimate in the proof.
check(60**200 > 2700**103 and F("51.96")**2 < 2700)
s = F("0.8274") * F("51.96")
exp_lower = sum(s**i / factorial(i) for i in range(101))
check(F("9.4") * 2700 * 60 < F(4,10**13) * exp_lower)
eps_sum = (4000-N) * F(22,10**13) + F(4,10**13)*(1+F(4000,7))
check(F("2.01") * eps_sum < h)
print("Verified all four finite enclosures and the rational tail estimates.")
