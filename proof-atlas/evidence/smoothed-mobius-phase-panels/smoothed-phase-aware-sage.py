"""Rigorous complex panels for the principal Dirichlet L-function."""
import hashlib
import json
from fractions import Fraction

from sage.all import ComplexBallField, QQ, RealBallField, RealIntervalField

H = 3000175332800
C = ComplexBallField(112)
B = RealBallField(112)
I = RealIntervalField(150)
J = C(0, 1)
LOG3 = B(3).log()


def q(x):
    f = Fraction(str(x))
    return QQ(f.numerator) / QQ(f.denominator)


def cb_rect(left, right, low, high):
    return C(I(left, right), I(low, high))


def label(rect):
    return [str(x) for x in rect]


def lf(s):
    return (1 - (-LOG3 * s).exp()) * s.zeta()


def analytic_bound(cx, height, radius):
    sigma_min = cx - radius
    cutoff = H + 10
    assert 0 < sigma_min < 1
    assert height - radius > H - 5
    assert (cx + radius)**2 + (height + radius)**2 < cutoff**2
    d = B(1 - sigma_min)
    strength = (d * B(cutoff).log()).exp()
    # Euler summation, and |1 - 3^(-s)| < 2.
    return 2 * (1 + (strength - 1) / d
                + strength / (height - radius)
                + strength / sigma_min)


def taylor_model(x, t, rs, radius, count):
    x, t, rs, radius = map(q, (x, t, rs, radius))
    t += H
    assert 0 < rs < radius
    center = C(x, t)
    w = (2 * B.pi() * J / count).exp()
    roots = [w**k for k in range(count)]
    samples = [lf(center + rs * u) for u in roots]
    coeff = [sum(samples[j] * roots[(-j * k) % count] for j in range(count)) / count
             for k in range(count)]
    v = B(rs / radius)
    truncation = analytic_bound(x, t, radius) * v**count / (1 - v)
    remainder = truncation * (1 + 1 / (1 - v**count))
    stamp = hashlib.sha256("\n".join(str(x) for x in samples).encode()).hexdigest()
    return (x, t - H, rs, coeff, B(remainder.upper()),
            dict(center=[str(x), str(t - H)], sample_radius=str(rs),
                 cauchy_radius=str(radius), sample_count=count,
                 remainder_upper=str(remainder.upper()), samples_sha256=stamp))


def polynomial(coeff, u):
    val = C(0)
    for a in reversed(coeff):
        val = a + u * val
    return val


def point_and_box(model, rect):
    x, t, rs, coeff, error, _ = model
    l, r, b, e = rect
    # Validate exact rational inclusion of all corners in the analytic disk.
    assert max((a - x)**2 for a in (l, r)) + max((s - t)**2 for s in (b, e)) <= rs**2
    return (C(polynomial(coeff, C((l + r - 2*x) / (2*rs), (b + e - 2*t) / (2*rs))).mid()),
            polynomial(coeff, cb_rect((l - x)/rs, (r - x)/rs, (b - t)/rs, (e - t)/rs)),
            error)


def lower_modulus(model, rect):
    anchor, value, error = point_and_box(model, rect)
    if anchor.contains_zero():
        return B(-1).lower()
    # Project onto the local complex phase. This uses the actual signed
    # displacement from the anchor, together with the Taylor error.
    projected = (value / anchor).real()
    length = abs(anchor)
    if projected.lower() <= 0:
        return B(-1).lower()
    return (length * projected - error).lower()


def certify(model, rectangle, floor=0, depth_limit=22):
    stack = [(tuple(map(q, rectangle)), 0)]
    minimum = None
    worst = None
    count = 0
    while stack:
        rect, depth = stack.pop()
        lower = lower_modulus(model, rect)
        if lower > floor:
            count += 1
            if minimum is None or lower < minimum:
                minimum, worst = lower, label(rect)
            continue
        if depth == depth_limit:
            point, hull, rem = point_and_box(model, rect)
            return dict(status="STALL", stall=label(rect), count=count, anchor=str(point),
                        polynomial_enclosure=str(hull), remainder_upper=str(rem.upper()))
        left, right, low, high = rect
        if right - left >= high - low:
            m = (right + left) / 2
            children = ((left, m, low, high), (m, right, low, high))
        else:
            m = (high + low) / 2
            children = ((left, right, low, m), (left, right, m, high))
        stack.extend((tile, depth + 1) for tile in reversed(children))
    return dict(status="PASS", rectangle=label(tuple(map(q, rectangle))), count=count,
                lower=str(minimum), worst_panel=worst)


def contour_slabs(start, end):
    result = []
    for k in range(start, end):
        low = q(-2) + q(k)/2
        high = low + q(1)/2
        center = (low+high)/2
        model = taylor_model('19/20', center, '27/100', '18/25', 36)
        status = certify(model, ('9/10', 1, low, high), floor=q(1)/20)
        result.append(dict(model=model[-1], phase=status))
    return result


def hardy(t):
    theta = C(q(1)/4, t/2).log_gamma().imag() - B(t/2)*B.pi().log()
    return ((J*theta).exp()*C(q(1)/2,t).zeta()).real()


def local_panels():
    low, high = q('9/32'), q('5/16')
    date = (low + high) / 2
    outer = taylor_model('9/10', date, '13/100', '7/10', 30)
    inner = taylor_model('13/20', date, '9/50', '11/20', 44)
    stops = tuple(map(q, (1, '9/10', '4/5', '7/10', '3/5', '11/20',
                            '51/100', '501/1000', '500001/1000000', '500000001/1000000000', '1/2')))
    rows = []
    for right,left in zip(stops, stops[1:]):
        model = outer if left >= q('4/5') else inner
        rows.append(certify(model, (left, right, low, high), depth_limit=64))
        if rows[-1]["status"] != "PASS":
            break
    t0, t1 = H+low, H+high
    z0, z1 = hardy(t0), hardy(t1)
    assert z0.upper() < 0 < z1.lower()
    bracket_left, bracket_right = low, high
    for _ in range(22):
        mid = (bracket_left + bracket_right) / 2
        z = hardy(H + mid)
        if z.upper() < 0:
            bracket_left = mid
        elif z.lower() > 0:
            bracket_right = mid
        else:
            break
    return dict(models=[outer[-1], inner[-1]], walk=rows,
                hardy_sign_change=[[str(low),str(z0)],[str(high),str(z1)]],
                hardy_bracket=[str(bracket_left),str(bracket_right)],
                hardy_bracket_decimal=[str(B(bracket_left)),str(B(bracket_right))])

def cutoff_certificate():
    pi = I.pi()
    t = I(H - 2)
    end = I(H + 2)
    a = 1 / I("5.5587")
    k = I("3.82113")
    def edge(height):
        log_height = height.log()
        return 1 - a / log_height - k / log_height**3
    def lip(height):
        y = height.log()
        return (a / y**2 + 3 * k / y**4) / height
    def cutoff(height):
        return (pi * height / 2 - 40) / (edge(height) - 1 / I(2))
    def kernel_log(height):
        return 253 * (24 * (height + 4)).log()
    def tail_weight(height):
        return 1200 * height.log() * (height + 3).sqrt()
    new = cutoff(end)
    old = cutoff(t)
    slope = 1 / (end * end.log()) + 1 / (2 * (end + 3)) + new * lip(end) - pi / 2
    side = I(9) / 10
    exponent = (side - 1/I(2))*new - pi*t/2
    lower_join_log = kernel_log(t) + exponent
    middle_log = I(2).log() + 1 + kernel_log(I(3000)) - 1500*pi
    assert edge(t) > side and edge(end) < 1
    assert new * I("1e-13") < 1
    assert slope < -1 and lip(end) < 1
    assert lower_join_log < -10000 and middle_log < -1800 and exponent < -10000
    # Gamma bound is 4 sqrt(t+3) e^(-pi*t/2); the phase slab bounds
    # |1/L| by 20. Contour factors 1/(2*pi) are discarded here.
    top = 160*(end+3).sqrt()*(-I(40)).exp()
    outer = 4*tail_weight(end)*(-I(40)).exp()
    slab = 160*(end-t)*(end+3).sqrt()*exponent.exp()
    lower_join = 2*lower_join_log.exp()
    middle = middle_log.exp()
    total = top + outer + slab + lower_join + middle
    assert total < I(".000002") and total + I(".960301") < 1
    enc = lambda v: [str(v.lower()),str(v.upper())]
    return dict(old_join=H-2,new_join=H+2,finite_edge="9/10",
                old_ln_cutoff=enc(old),ln_cutoff=enc(new),ln_gain=enc(new-old),
                outer_edge_at_new_join=enc(edge(end)),
                finite_edge_exponent=enc(exponent),outer_log_derivative_upper=enc(slope),
                upper_excluding_low_height=enc(total))


def integer_inverse():
    # Demonstration of the exact coefficient identity, on integer indices.
    from sage.all import divisors, moebius
    chi = lambda n: int(n % 3 != 0)
    result = {}
    for n in range(1, 721):
        signed = [int(moebius(d))*chi(d)*chi(n//d) for d in divisors(n)]
        assert sum(signed) == int(n == 1)
        if n in (1, 30, 35, 720):
            result[str(n)] = signed
    return result

if __name__ == "__main__":
    slabs = contour_slabs(0, 8)
    assert all(row["phase"]["status"] == "PASS" for row in slabs)
    local = local_panels()
    assert all(row["status"] == "PASS" for row in local["walk"][:-1])
    assert local["walk"][-2]["rectangle"][0] == "500000001/1000000000"
    assert local["walk"][-1]["status"] == "STALL"
    print(json.dumps(dict(slabs=slabs, local=local, cutoff=cutoff_certificate(),
                          inverse=integer_inverse(),
                          oracle_alpha={str(k): str(QQ(24)**k) for k in (1, 0, -1)})))
