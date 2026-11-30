"""Exact finite checks of the Farey sampling estimate."""
from fractions import Fraction as F
from itertools import pairwise
from math import gcd


def check(n):
    points = sorted(F(a, q) for q in range(1, n + 1)
                    for a in range(1, q + 1) if gcd(a, q) == 1)
    m = len(points)
    energy = sum((i - m * x) ** 2 for i, x in enumerate(points, 1)) / m + F(1, 12)
    integral = F(0)
    all_offsets = F(0)
    parent_offsets = F(0)
    previous_end = F(0)
    local_total = F(0)
    for i, (x, y) in enumerate(pairwise([F(0)] + points)):
        left, right = i - m * x + F(1, 2), i - m * y + F(1, 2)
        integral += (y - x) * (left**2 + left*right + right**2) / 3
        if x:
            q = x.denominator
            h = F(1, 2*q*n)
            assert previous_end <= x-h and x+h < y
            previous_end = x+h
            offset = i - m*x
            # Exact integration of the affine discrepancy on each side of x.
            intervals = ((x-h, x, i-1), (x, x+h, i))
            payment = F(0)
            for a, b, rank in intervals:
                lval, rval = rank + F(1, 2) - m*a, rank + F(1, 2) - m*b
                payment += (b-a)*(lval**2+lval*rval+rval**2)/3
            correction = 2*(h/4-m*h*h/2+m*m*h**3/3)
            assert payment == offset**2/(q*n) + correction and correction >= 0
            local_total += payment
            all_offsets += offset**2 / q
            if q <= n//4:
                parent_offsets += offset**2 / q
    assert integral == energy
    assert parent_offsets <= all_offsets <= n*local_total <= n*energy


if __name__ == "__main__":
    for n in range(2, 65):
        check(n)
    print("PASS: 63 Farey orders, original ranks, exact rational arithmetic")
