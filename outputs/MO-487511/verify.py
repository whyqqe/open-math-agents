"""Exact finite certificate for the accompanying Chebyshev bound. Python 3."""

from fractions import Fraction
from math import isqrt

K = 274
L = 55_000
X = 300_000
SCALE = 10**10


def log_mantissa(num, den):
    """Integer endpoints enclosing SCALE * log(num/den), for 1 <= num/den <= 2."""
    assert den <= num <= 2 * den
    a, b = num - den, num + den
    ap, bp = a, b
    lower = 0
    for j in range(12):
        lower += (2 * SCALE * ap) // ((2 * j + 1) * bp)
        ap *= a * a
        bp *= b * b
    # At most 12 units from the floors and one from the geometric tail.
    assert 2 * SCALE * 9 < 25 * 8 * 3**25
    return lower, lower + 13


LOG2 = log_mantissa(2, 1)


def log_bounds(n):
    exponent = n.bit_length() - 1
    low, high = log_mantissa(n, 1 << exponent)
    return low + exponent * LOG2[0], high + exponent * LOG2[1]


def factorial_weights():
    mu = [0] * (K + 1)
    mu[1] = 1
    for d in range(1, K + 1):
        for multiple in range(2 * d, K + 1, d):
            mu[multiple] -= mu[d]
    weights = [Fraction(v) for v in mu]
    weights.append(-(K + 1) * sum(weights[d] / d for d in range(1, K + 1)))
    return weights


def verify_weights():
    weights = factorial_weights()
    D = K + 1
    assert sum(weights[d] / d for d in range(1, D + 1)) == 0
    assert sum(map(abs, weights)) < 170
    upper = Fraction(0)
    for d in range(1, D + 1):
        lo, hi = log_bounds(d)
        upper -= weights[d] * (lo if weights[d] >= 0 else hi) / (d * SCALE)
    assert upper < Fraction(10007, 10000)

    # Work with integers in units of 1/den throughout the floor-function sieve.
    den = weights[D].denominator
    numerators = [int(w * den) for w in weights]
    jumps = [0] * (L + 1)
    for d, coefficient in enumerate(numerators[1:], 1):
        if coefficient:
            for n in range(d, L + 1, d):
                jumps[n] += coefficient
    value = peak = 0
    cost = Fraction(0)
    for n in range(1, L + 1):
        value += jumps[n]
        deficit = den - value
        if deficit > peak:
            cost += Fraction(deficit - peak, n)
            peak = deficit
    ceiling = den + sum(max(c, 0) for c in numerators)
    cost += Fraction(ceiling - peak, L + 1)
    assert cost / den < Fraction(212, 10000)
    assert 2 * LOG2[1] < 14 * SCALE // 10
    assert log_bounds(X)[1] < 13 * SCALE
    print("Weight, logarithm, and floor-function bounds verified.")


def verify_prime_powers():
    prime = bytearray([1]) * (X + 1)
    prime[0:2] = bytes(2)
    for p in range(2, isqrt(X) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((X - p*p) // p + 1)
    increments = [0] * (X + 1)
    lower113 = 0
    for p in range(2, X + 1):
        if prime[p]:
            lo, hi = log_bounds(p)
            q = p
            while q <= X:
                increments[q] += hi
                if q <= 113:
                    lower113 += lo
                q *= p
    total = 0
    for n in range(1, X + 1):
        total += increments[n]
        if n == 113:
            assert lower113 * 10**6 > 1_038_820 * SCALE * n
            assert total * 10**6 < 1_038_821 * SCALE * n
        else:
            assert total * 10**4 < 10_384 * SCALE * n
    print("Prime-power bounds verified through 300000; unique maximum at 113.")


if __name__ == "__main__":
    verify_weights()
    verify_prime_powers()
