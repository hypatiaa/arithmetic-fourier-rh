"""Exact integer checks for the odd-order filter and square-shell cutoff average."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod

import numpy as np


def odd_order_check():
    weights = {}
    for n in range(18, 36):
        if gcd(n, 6) != 1:
            continue
        factors = [p for p in (5, 7, 11, 13, 17, 19, 23, 29, 31) if n % p == 0]
        if any(n % (p*p) == 0 for p in factors):
            continue
        m = n // gcd(n, 120)
        weights[m] = weights.get(m, 0) + (-1) ** len(factors)
    assert weights == {19: -1, 23: -1, 29: -1, 31: -1, 7: 1}
    host = lcm(*weights)
    for r in (1, 7, 19, 7*23, host):
        collapsed = []
        for m in weights:
            spacing = Fraction(r, 2*m)
            if spacing.denominator == 2:
                collapsed.append(m)
        assert set(collapsed) == {m for m in weights if r % m == 0}
    # Each order in this fixture is prime. Compress the unit average by gcd(j,L).
    squared = Fraction(0)
    for length in range(len(weights)+1):
        for subset in combinations(weights, length):
            divisor = prod(subset)
            class_size = prod(m-1 for m in weights if divisor % m)
            projected = sum(Fraction(h * (m-1 if divisor % m == 0 else -1), m-1)
                            for m, h in weights.items())
            squared += class_size * projected**2
            if divisor == host:
                assert projected == -3
    energy = sum(Fraction(h*h, m-1) for m, h in weights.items())
    assert squared / host == energy
    print(f"odd orders {sorted(weights.items())}, L={host}, projected energy={energy}")


def square_shell(b, peak=None):
    start, stop = b*b, (b+1)**2
    width = stop-start
    primes = [p for p in range(2, isqrt(stop-1)+1)
              if all(p % k for k in range(2, isqrt(p)+1))]
    upper = np.zeros(width, dtype=np.int8)
    half_start = start // 2
    lower = np.zeros(stop//2-half_start+1, dtype=np.int8)
    opening = signed_ramp = prime_ramp = core = 0
    for left in range(max(1, half_start), stop, 500_000):
        right = min(left+500_000, stop)
        n = np.arange(left, right, dtype=np.int64)
        rem = n.copy()
        count = np.zeros(len(n), dtype=np.uint8)
        valid = (n % 2 != 0) & (n % 3 != 0)
        for p in primes:
            first = (-left) % p
            rem[first::p] //= p
            count[first::p] += 1
            valid[(-left) % (p*p)::p*p] = False
        count += rem > 1
        c = np.where(valid, 1 - 2*(count.astype(np.int8) % 2), 0)
        opening += int(c[(n > half_start) & (n <= start)].sum())
        ramp = (np.maximum(0, stop-np.maximum(n, start))
                - np.maximum(0, stop-np.maximum(2*n, start)))
        signed_ramp += int((c*ramp).sum())
        core += int(c[ramp == width].sum())
        prime_ramp -= int(ramp[valid & (count == 1)].sum())
        for base, target in ((start, upper), (half_start, lower)):
            lo, hi = max(base,left), min(base+len(target),right)
            if lo < hi:
                target[lo-base:hi-base] = c[lo-left:hi-left]
    values = [opening]
    for t in range(start+1, stop):
        step = int(upper[t-start]) if t % 2 else -int(lower[t//2-half_start])
        values.append(values[-1]+step)
    assert sum(values) == signed_ramp
    assert max(abs(width*v-signed_ramp) for v in values) <= b*width
    if peak is not None:
        assert values[peak-start] == -2739
    print(f"B={b} range=[{start},{stop}) V=[{min(values)},{max(values)}] "
          f"mean={Fraction(signed_ramp,width)} prime numerator={prime_ramp} "
          f"other numerator={signed_ramp-prime_ramp} width={width} core={core} "
          f"edge mean={Fraction(signed_ramp,width)-core}")


if __name__ == "__main__":
    odd_order_check()
    for side in (3, 10, 100, 1000):
        square_shell(side)
    square_shell(isqrt(73_791_943), 73_791_943)
