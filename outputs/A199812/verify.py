"""Exact rational certificate for the constants in the A199812 proof."""

from fractions import Fraction as F
from math import comb


def tree_counts(n):
    # T = x product_(j>=1) (1-x^j)^(-t_j).  t_j is already
    # known when its factor is inserted.  Keep degrees through n-1.
    series = [1] + [0] * (n - 1)
    counts = [0]
    for j in range(1, n + 1):
        t = series[j - 1]
        counts.append(t)
        updated = series.copy()
        for k in range(1, (n - 1) // j + 1):
            ways = comb(t + k - 1, k)
            for i in range(n - k * j):
                updated[i + k * j] += ways * series[i]
        series = updated
    return counts


def bounds(x, coefficients):
    # H(x) = sum h_l x^l and D(x) = x H'(x).
    n = len(coefficients) - 1
    q = 2 * x
    h = sum(v * x**i for i, v in enumerate(coefficients))
    d = sum(i * v * x**i for i, v in enumerate(coefficients))
    ht = q**(n + 1) / (1 - q)
    dt = q**(n + 1) * ((n + 1) - n * q) / (1 - q)**2
    return h, h + ht, d, d + dt


def log_inverse_bounds(x):
    t = (1 - x) / (1 + x)
    n = 32
    lo = 2 * sum(t**(2*k + 1) / (2*k + 1) for k in range(n))
    return lo, lo + 2 * t**(2*n + 1) / ((2*n + 1) * (1-t*t))


def atan_bounds(x):
    # Alternating arctangent series, 20 and 21 terms.
    lo = sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(20))
    return lo, lo + x**41 / 41


def verify():
    degree = 120
    trees = tree_counts(degree // 2)
    h = [sum((F(j * trees[j], i) for j in range(1, i // 2 + 1)
              if i % j == 0), F(0)) for i in range(degree + 1)]
    left, right = F('0.33832185689'), F('0.33832185691')
    _, hl, dl, _ = bounds(left, h)
    hr, _, _, dr = bounds(right, h)
    assert 1 + hl < log_inverse_bounds(left)[0]
    assert 1 + hr > log_inverse_bounds(right)[1]
    assert F('2.95576528') < 1/right < 1/left < F('2.95576530')
    a, b = atan_bounds(F(1, 5))
    c, e = atan_bounds(F(1, 239))
    pi_lo, pi_hi = 16*a - 4*e, 16*b - 4*c
    low_sq = (1 + dl) / (2 * pi_hi * (1-left)**2)
    high_sq = (1 + dr) / (2 * pi_lo * (1-right)**2)
    assert F('0.66486102')**2 < low_sq <= high_sq < F('0.66486105')**2
    print('0.33832185689 < rho < 0.33832185691')
    print('2.95576528 < d < 2.95576530')
    print('0.66486102 < c < 0.66486105')


if __name__ == '__main__':
    verify()
