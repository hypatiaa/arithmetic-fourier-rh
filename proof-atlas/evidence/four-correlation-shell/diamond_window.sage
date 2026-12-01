"""Regroup the four weighted correlations over the smaller original window."""
from math import gcd, isqrt

lo, hi = 6494029, 6496576
B = isqrt(lo)
assert isqrt(hi) == B
x = B // 4
strip = range(39*x//40 + 1, x+1)
mu = [0] + [int(moebius(i)) for i in range(1, hi//strip.start + 1)]

def hits(a, j, b):
    return max(0, hi-max(lo, j*a*b)+1) if b > B else 0

signed = raw = grouped = 0
for a in strip:
    if not mu[a]:
        continue
    for j in range(1, 5):
        scale = 12 // j
        for r in range(1, hi//(a*j)+1):
            if gcd(r, 15) != 1 or not mu[r]:
                continue
            weights = [hits(a, j, d*r) for d in (1, 3, 5, 15)]
            diff = weights[0] - weights[1] - weights[2] + weights[3]
            signed += scale * mu[a] * mu[r] * diff
            grouped += scale * abs(diff)
            raw += scale * sum(weights)

totals = [QQ(v)/12 for v in (signed, raw, grouped)]
assert totals == [-QQ(436199)/3, QQ(786623695)/6, QQ(673862023)/6]
print("signed, absolute before grouping, absolute after grouping:", totals)
