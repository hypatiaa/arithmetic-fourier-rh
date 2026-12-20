"""Independent, standard-library-only check of the 37a1 saturation argument.

This does not import the note's compute.py or its RESULTS.json.
"""

from fractions import Fraction as F
from math import gcd, isqrt
import json
from pathlib import Path


def product(u, v):
    out = [0] * (len(u) + len(v) - 1)
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            out[i + j] += x * y
    return out


def add_polys(u, v):
    return [x + y for x, y in zip(u, v)]


# Coefficient i denotes a^(degree-i) d^i. Check the two degree-7
# homogeneous Bezout identities independently from their stated coefficients.
f = [1, 0, 2, -2, 1]
g = [0, 4, 0, -4, 1]
u1, v1 = [0, -48, 0, 64], [12, 0, 20, -27]
u2, v2 = [37, 4, -26, 6], [-1, -12, 14, -6]
assert add_polys(product(u1, f), product(v1, g)) == [0] * 7 + [37]
assert add_polys(product(u2, f), product(v2, g)) == [37] + [0] * 7
assert sum(map(abs, u1 + v1)) == 171
assert sum(map(abs, u2 + v2)) == 106


def count_points_mod(p):
    # Independent elementary count; the model has good reduction at 2, 3.
    return 1 + sum(
        (y*y + y - x*x*x + x) % p == 0
        for x in range(p) for y in range(p)
    )


counts = {p: count_points_mod(p) for p in (2, 3, 37)}
assert counts == {2: 5, 3: 7, 37: 39}
assert 37 + 1 - counts[37] == -1


def double_x(a, d):
    num = a**4 + 2 * a*a*d*d - 2*a*d**3 + d**4
    den = 4*a**3*d - 4*a*d**3 + d**4
    common = gcd(num, den)
    assert common in (1, 37)
    a, d = num // common, den // common
    if d < 0:
        a, d = -a, -d
    assert d > 0 and gcd(a, d) == 1
    return a, d


a, d = 0, 1
for _ in range(12):
    a, d = double_x(a, d)
bits = max(abs(a), d).bit_length()
assert bits == 1237122


def log_atanh(q, terms=50):
    """Rational log brackets, using log(y)=2 atanh((y-1)/(y+1))."""
    assert q >= 1
    k = q.numerator.bit_length() - q.denominator.bit_length()
    if k < 0:
        k = 0
    while F(2)**k > q:
        k -= 1
    while F(2)**(k+1) <= q:
        k += 1
    y = q/F(2)**k

    def core(v):
        z = (v-1)/(v+1)
        s = sum((2*z**(2*j+1)/F(2*j+1) for j in range(terms)),F(0))
        rem = 2*z**(2*terms+1)/(F(2*terms+1)*(1-z*z))
        return s,s+rem

    l2 = core(F(2))
    ly = core(y)
    return k*l2[0]+ly[0],k*l2[1]+ly[1]


def decimal_bracket(iv, places):
    den = 10**places
    lo = iv[0]*den
    hi = iv[1]*den
    lo_i = lo.numerator//lo.denominator
    hi_i = -(-hi.numerator//hi.denominator)
    def fmt(i):
        return ('-' if i < 0 else '') + str(abs(i)//den) + '.' + str(abs(i)%den).zfill(places)
    return fmt(lo_i),fmt(hi_i)


# Only the top 128 exact bits of max(|a|,d) are needed to bound its log.
M = max(abs(a),d)
shift = bits-128
top = M >> shift
log2_iv = log_atanh(F(2))
log171_iv = log_atanh(F(171))
ylo_iv = log_atanh(F(top,2**127))
yhi_iv = log_atanh(F(top+1,2**127))
logM_iv = ((bits-1)*log2_iv[0]+ylo_iv[0],(bits-1)*log2_iv[1]+yhi_iv[1])
err_hi = log171_iv[1]/3
fine_hhat_iv = ((logM_iv[0]-err_hi)/4**12,(logM_iv[1]+err_hi)/4**12)
assert fine_hhat_iv[0] > F(1,20)

# Elementary rational bounds:
# 17/25 < log(2) < 7/10 (the first inequality follows from the
# positive atanh(1/3) series; the second from the exponential series).
# log(171) < 6 because sum_{k=0}^5 6^k/k! > 171.
# Thus the height comparison has C/3 < 2. No interval library is used.
power = 4**12
hhat_lower = F((bits - 1) * 17, 25 * power) - F(2, power)
hhat_upper = F(bits * 7, 10 * power) + F(2, power)
assert 0 < hhat_lower < hhat_upper
assert hhat_lower > F(1, 20)
q_naive_upper = hhat_upper / 4 + 2
# log(8)=3 log(2)>51/25. A hypothetical divisor Q therefore has
# max(|numerator(x(Q))|, denominator(x(Q))) < 8.
assert q_naive_upper < F(51, 25)


def point_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x1, y1 = p
    x2, y2 = q
    if x1 == x2 and y1 + y2 == -1:
        return None
    if p == q:
        slope = (3*x1*x1 - 1) / (2*y1 + 1)
    else:
        slope = (y2 - y1) / (x2 - x1)
    intercept = y1 - slope*x1
    x3 = slope*slope - x1 - x2
    y3 = -slope*x3 - intercept - 1
    assert y3*y3 + y3 == x3*x3*x3 - x3
    return x3, y3


p = (F(0), F(0))
q = None
xs_of_multiples = {}
for n in range(1, 8):
    q = point_add(q, p)
    assert q is not None
    xs_of_multiples[str(q[0])] = n

found = []
for denominator in range(1, 8):
    for numerator in range(-7, 8):
        if gcd(numerator, denominator) != 1:
            continue
        square = denominator * (4*numerator**3 - 4*numerator*denominator**2 + denominator**3)
        if square >= 0 and isqrt(square)**2 == square:
            x = F(numerator, denominator)
            found.append(str(x))
assert set(found) == {'-1', '0', '1', '2', '6', '1/4'}
assert all(x in xs_of_multiples for x in found)

# Every point in this box is ±mP for m>=1. Given the standard quadratic
# canonical-height theorem, its height is >= hhat(P) > hhat(P)/4.
# Therefore P=nQ, n>=2, has no solution. This establishes primitivity,
# independently of the note's mpmath intervals and numerical regulator.
result = {
    'curve': 'y^2+y=x^3-x',
    'bezout_identity_1': '37 d^7 verified',
    'bezout_identity_2': '37 a^7 verified',
    'point_counts': counts,
    'a_37': -1,
    'gcd_bound': 'gcd(F,G) divides 37 for coprime (a,d)',
    'x_2pow12P_bit_length': bits,
    'hhat_P_coarse_lower': str(hhat_lower),
    'hhat_P_coarse_upper': str(hhat_upper),
    'hhat_P_fine_bracket_13_places': decimal_bracket(fine_hhat_iv,13),
    'hypothetical_divisor_h_naive_upper': str(q_naive_upper),
    'search_box': 7,
    'found_x': found,
    'matching_multiples': {x: xs_of_multiples[x] for x in found},
    'conclusion': 'P is primitive, given the canonical-height theorem; rank one is separate',
}
Path(__file__).with_name('AUDIT_EXACT.json').write_text(
    json.dumps(result, indent=2, sort_keys=True) + '\n', encoding='utf-8'
)
print(json.dumps(result, sort_keys=True))
