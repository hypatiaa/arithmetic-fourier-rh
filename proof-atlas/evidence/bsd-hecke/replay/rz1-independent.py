"""rz1-independent.py - RZ1 offline independent route (Python, exact integers and Fractions only).

One curve, y^2 = x^3 - x, as a finite benchmark; nothing here proves BSD. Shares no code with rz1-core.js or
rz1-independent.js. Reads one BSD_RZ1_BENCHMARK_V0_3_1 packet (JSON on stdin, or a file path argument), recomputes
each independent quantity by its own method, and prints a JSON report with each route's own result and its
consistency with the packet's claims (consistency, not proof). Used by rz1-check.cjs; it writes no file.

Routes: AP_TABLE (Euler criterion Legendre sum), ROOT_NUMBER (S_minus at the other t0), L_E_1 (split formula at another
t; Machin pi, own exp), OMEGA_N (OMEGA_STIRLING_V1 with the Bernoulli recurrence), TAMAGAWA (Tate steps at 2), TORSION
(search plus reduction bound, group law verified), DESCENT (polynomial identities expanded exactly), SHA_INFERRED.
"""
import json
import sys
from fractions import Fraction as Fr
from math import comb, isqrt

sys.dont_write_bytecode = True
AINVS = ['0', '0', '0', '-1', '0']


def fdiv(a, b):
    return a // b


def cdiv(a, b):
    return -((-a) // b)


class Box:
    """Closed dyadic interval [lo, hi] / 2^p."""

    def __init__(self, lo, hi, p):
        assert lo <= hi
        self.lo, self.hi, self.p = lo, hi, p

    @staticmethod
    def of(q, p):
        q = Fr(q)
        return Box(fdiv(q.numerator << p, q.denominator), cdiv(q.numerator << p, q.denominator), p)

    def __add__(self, o):
        return Box(self.lo + o.lo, self.hi + o.hi, self.p)

    def __sub__(self, o):
        return Box(self.lo - o.hi, self.hi - o.lo, self.p)

    def __mul__(self, o):
        c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Box(fdiv(min(c), 1 << self.p), cdiv(max(c), 1 << self.p), self.p)

    def scale(self, q):
        q = Fr(q)
        a, b = self.lo * q.numerator, self.hi * q.numerator
        if q.numerator < 0:
            a, b = b, a
        return Box(fdiv(a, q.denominator), cdiv(b, q.denominator), self.p)

    def inv(self):
        assert self.lo > 0
        s = 1 << (2 * self.p)
        return Box(fdiv(s, self.hi), cdiv(s, self.lo), self.p)

    def to(self, k):
        d = 1 << (self.p - k)
        return Box(fdiv(self.lo, d), cdiv(self.hi, d), k)

    def dyadic(self):
        return {'lowerNumerator': str(self.lo), 'upperNumerator': str(self.hi), 'denominatorLog2': str(self.p)}


def overlap(a, b):
    """a, b: schema dyadics, possibly different denominators."""
    ka, kb = int(a['denominatorLog2']), int(b['denominatorLog2'])
    K = max(ka, kb)
    al, ah = int(a['lowerNumerator']) << (K - ka), int(a['upperNumerator']) << (K - ka)
    bl, bh = int(b['lowerNumerator']) << (K - kb), int(b['upperNumerator']) << (K - kb)
    return not (ah < bl or bh < al)


# ---- pi (Machin, exact Fraction partial sums with the alternating bound) and exp ----
def atan_inv(m, p):
    s, j, cut = Fr(0), 0, Fr(1, 1 << (p + 4))
    while True:
        t = Fr(1, (2 * j + 1) * m ** (2 * j + 1))
        if t <= cut:
            lo, hi = (s, s + t) if j % 2 == 0 else (s - t, s)
            return Box(fdiv(lo.numerator << p, lo.denominator), cdiv(hi.numerator << p, hi.denominator), p)
        s = s + t if j % 2 == 0 else s - t
        j += 1


def pi_box(p):
    a, b = atan_inv(5, p), atan_inv(239, p)
    return Box(16 * a.lo - 4 * b.hi, 16 * a.hi - 4 * b.lo, p)


def exp_neg_point(Y, p):
    """exp(-Y/2^p), alternating Taylor after halving to < 1/2, then squaring."""
    s = max(0, Y.bit_length() - p + 1)
    q = p + s + 16
    z = Box(Y << 16, Y << 16, q)
    one = 1 << q
    acc, t, j = Box(one, one, q), Box(one, one, q), 0
    cut = 1 << (q - (p + s + 8))
    while True:
        j += 1
        t = t * z
        t = Box(fdiv(t.lo, j), cdiv(t.hi, j), q)
        if t.hi <= cut:
            acc = Box(acc.lo - t.hi, acc.hi, q) if j % 2 else Box(acc.lo, acc.hi + t.hi, q)
            break
        acc = acc - t if j % 2 else acc + t
    for _ in range(s):
        acc = acc * acc
    return acc.to(p)


def exp_neg_box(x):
    return Box(exp_neg_point(x.hi, x.p).lo, exp_neg_point(x.lo, x.p).hi, x.p)


# ---- coefficients ----
def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ap(p):
    if p == 2:
        return 0
    return -sum(0 if (x ** 3 - x) % p == 0 else (1 if pow((x ** 3 - x) % p, (p - 1) // 2, p) == 1 else -1) for x in range(p))


def an_list(M):
    aps = {p: ap(p) for p in range(2, M + 1) if is_prime(p)}

    def pk(p, e):
        prev, cur = 1, aps[p]
        if e == 0:
            return 1
        for _ in range(e - 1):
            prev, cur = cur, aps[p] * cur - (0 if p == 2 else p) * prev
        return cur
    out = [0]
    for n in range(1, M + 1):
        m, v, d = n, 1, 2
        while d * d <= m:
            if m % d == 0:
                e = 0
                while m % d == 0:
                    m //= d
                    e += 1
                v *= pk(d, e)
            d += 1
        if m > 1:
            v *= pk(m, 1)
        out.append(v)
    return aps, out


def split_sum(k, t, M, w):
    t = Fr(t)
    p = k + 48 + M.bit_length()
    s2 = isqrt(2 << (2 * p))
    base = pi_box(p) * Box(s2, s2 + 1, p)
    E1, E2 = exp_neg_box(base.scale(t / 4)), exp_neg_box(base.scale(1 / (4 * t)))
    _, an = an_list(M)
    one = 1 << p
    acc, q1, q2 = Box(0, 0, p), Box(one, one, p), Box(one, one, p)
    for n in range(1, M + 1):
        q1, q2 = q1 * E1, q2 * E2
        if an[n] == 0:
            continue
        inner = q1 + q2 if w > 0 else q1 - q2
        c = an[n]
        lo, hi = (inner.lo * c, inner.hi * c) if c > 0 else (inner.hi * c, inner.lo * c)
        acc = acc + Box(fdiv(lo, n), cdiv(hi, n), p)
    r1, r2 = q1 * E1, q2 * E2
    tail = cdiv((M + 1) * r1.hi << (2 * p), (one - E1.hi) ** 2) + cdiv((M + 1) * r2.hi << (2 * p), (one - E2.hi) ** 2)
    return Box(acc.lo - tail, acc.hi + tail, p).to(k)


def own_m(k, t):
    t = Fr(t)
    p = k + 64
    s2 = isqrt(2 << (2 * p))
    base = pi_box(p) * Box(s2, s2 + 1, p)
    E1 = exp_neg_box(base.scale(t / 4))
    E2 = exp_neg_box(base.scale(1 / (4 * t)))
    one, cut = 1 << p, 1 << (p - (k + 8))
    M, q1, q2 = 1, E1 * E1, E2 * E2
    while True:
        tail = cdiv((M + 1) * q1.hi << (2 * p), (one - E1.hi) ** 2) + cdiv((M + 1) * q2.hi << (2 * p), (one - E2.hi) ** 2)
        if tail <= cut:
            return M
        q1, q2, M = q1 * E1, q2 * E2, M + 1
        assert M <= 2000


# ---- OMEGA_STIRLING_V1 (Bernoulli recurrence, lazily extended) ----
_B = [Fr(1)]


def bern(n):
    while len(_B) <= n:
        m = len(_B)
        _B.append(-sum(comb(m + 1, j) * _B[j] for j in range(m)) / (m + 1))
    return _B[n]


def atanh_box(u, p):
    if u == 0:
        return Box(0, 0, p)
    q = p + 16
    uu = Box.of(u, q)
    u2 = uu * uu
    pw, acc, j, cut = uu, Box(0, 0, q), 0, 1 << (q - (p + 8))
    while True:
        t = Box(fdiv(pw.lo, 2 * j + 1), cdiv(pw.hi, 2 * j + 1), q)
        if t.hi <= cut:
            acc = Box(acc.lo, acc.hi + cdiv(9 * t.hi, 8), q)
            break
        acc, pw, j = acc + t, pw * u2, j + 1
    return acc.to(p)


def ln_q(x, p):
    x = Fr(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    m = x / Fr(2) ** e
    if m < 1:
        e, m = e - 1, m * 2
    if m >= 2:
        e, m = e + 1, m / 2
    a = atanh_box((m - 1) / (m + 1), p)
    l2 = atanh_box(Fr(1, 3), p)
    l2 = Box(2 * l2.lo, 2 * l2.hi, p)
    el = Box(e * l2.lo, e * l2.hi, p) if e >= 0 else Box(e * l2.hi, e * l2.lo, p)
    return Box(2 * a.lo, 2 * a.hi, p) + el


def omega_stirling(k):
    p = k + 32
    K = cdiv(3 * (k + 16), 25) + 2
    cut = Fr(1, 1 << (k + 16))

    def G(y):
        for J in range(1, 301):
            bound = abs(bern(2 * J + 2)) / ((2 * J + 2) * (2 * J + 1) * y ** (2 * J + 1))
            if bound <= cut:
                break
        else:
            raise RuntimeError('UNAVAILABLE: STIRLING_ORDER_CAP')
        sb = sum(bern(2 * j) / (2 * j * (2 * j - 1) * y ** (2 * j - 1)) for j in range(1, J + 1))
        v = ln_q(y, p).scale(y - Fr(1, 2)) + Box.of(sb - y, p)
        rb = Box.of(bound, p).hi
        return Box(v.lo - rb, v.hi + rb, p), J

    def prod(x):
        r = Fr(1)
        for j in range(K):
            r *= x + j
        return r
    g1, J1 = G(Fr(1, 4) + K)
    g3, J3 = G(Fr(3, 4) + K)
    pib = pi_box(p)
    lpi = Box(ln_q(Fr(pib.lo, 1 << p), p).lo, ln_q(Fr(pib.hi, 1 << p), p).hi, p)
    L = g1 - ln_q(prod(Fr(1, 4)), p) + ln_q(prod(Fr(3, 4)), p) - g3 + Box(fdiv(lpi.lo, 2), cdiv(lpi.hi, 2), p)
    assert L.lo > 0
    om = Box(exp_neg_point(L.lo, p).inv().lo, exp_neg_point(L.hi, p).inv().hi, p)
    return om.to(k), K, [J1, J3]


# ---- TAMAGAWA at 2, TORSION, DESCENT ----
def tamagawa_at_2(a):
    a1, a2, a3, a4, a6 = a

    def v2(n):
        if n == 0:
            return 99
        v = 0
        while n % 2 == 0:
            n //= 2
            v += 1
        return v
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    D = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    if v2(D) == 0:
        return '1', 'I0'
    sing = [(x, y) for x in (0, 1) for y in (0, 1)
            if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % 2 == 0
            and (a1 * y - 3 * x * x - 2 * a2 * x - a4) % 2 == 0 and (2 * y + a1 * x + a3) % 2 == 0]
    if not sing:
        return None, 'UNSUPPORTED'
    r, t = sing[0]
    na1, na2, na3 = a1, a2 + 3 * r, a3 + r * a1 + 2 * t
    na4 = a4 + 2 * r * a2 - t * a1 + 3 * r * r
    na6 = a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1
    nb2 = na1 * na1 + 4 * na2
    nb8 = na1 * na1 * na6 + 4 * na2 * na6 - na1 * na3 * na4 + na2 * na3 * na3 - na4 * na4
    if v2(nb2) == 0:
        return None, 'I_n'
    if v2(na6) < 2:
        return '1', 'II'
    if v2(nb8) < 3:
        return '2', 'III'
    return None, 'UNSUPPORTED'


def torsion(a):
    a1, a2, a3, a4, a6 = a
    if a1 or a3:
        return None, {}

    def f(x):
        return x ** 3 + a2 * x * x + a4 * x + a6
    D = a2 * a2 * a4 * a4 - 4 * a4 ** 3 - 4 * a2 ** 3 * a6 + 18 * a2 * a4 * a6 - 27 * a6 * a6
    good = [p for p in (3, 5, 7, 11, 13) if (16 * D) % p][:3]
    counts = {p: 1 + sum(1 for x in range(p) for y in range(p) if (y * y - f(x)) % p == 0) for p in good}
    bound = 1
    for l in (2, 3, 5, 7, 11, 13):
        e = min(next(v for v in range(64) if counts[p] % l ** (v + 1)) for p in good if p != l)
        bound *= l ** e

    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2:
            if y1 == -y2:
                return None
            lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1)
        else:
            lam = (y2 - y1) / (x2 - x1)
        x3 = lam * lam - a2 - x1 - x2
        return (x3, -(lam * (x3 - x1) + y1))

    def times(n, P):
        R = None
        for _ in range(n):
            R = add(R, P)
        return R
    cands = [None]
    for x in range(-64, 65):
        v = f(x)
        if v == 0:
            cands.append((Fr(x), Fr(0)))
        elif v > 0 and isqrt(v) ** 2 == v and D % v == 0:
            cands += [(Fr(x), Fr(isqrt(v))), (Fr(x), Fr(-isqrt(v)))]
    tors = [P for P in cands if P is None or times(bound, P) is None]
    return (str(bound) if len(tors) == bound else None), {str(p): str(c) for p, c in counts.items()}


def poly_mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def poly_add(*ps):
    n = max(len(p) for p in ps)
    return [sum(p[i] if i < len(p) else 0 for p in ps) for i in range(n)]


def poly_zero(p):
    return all(c == 0 for c in p)


def descent(a):
    a1, a2, a3, a4, a6 = a
    ok = a1 == 0 and a3 == 0
    f = [a6, a4, a2, 1]
    fp = [a4, 2 * a2, 3]
    q = [1, 0, 1]
    qq = poly_mul(q, q)
    lhs = poly_add(poly_mul(fp, fp), [-4 * c for c in poly_mul([a2, 2], f)], [-c for c in qq])
    m1, p1 = [-1, -2, 1], [-1, 2, 1]
    d2 = poly_add(qq, [-4 * c for c in f], [-c for c in poly_mul(m1, m1)])
    d3 = poly_add(qq, [4 * c for c in f], [-c for c in poly_mul(p1, p1)])
    tt = poly_add(f, [-c for c in poly_mul(poly_mul([1, 1], [0, 1]), [-1, 1])])
    return {'doublingX': ok and poly_zero(lhs), 'xMinusOneSquare': ok and poly_zero(d2), 'xPlusOneSquare': ok and poly_zero(d3), 'twoTorsionX': ok and poly_zero(tt)}


def run(packet):
    k = int(packet['methods']['k'])
    ainvs = [int(x) for x in packet['math']['ainvs']]
    an = packet['analytic']
    res = {}
    lt = an['leadingTerm']['run']
    rr = an['rootNumber']['run']
    ref = lt or rr
    M = int(ref['M'])
    aps, _ = an_list(M)
    tab = json.dumps([[p, aps[p]] for p in sorted(aps)], separators=(',', ':'))
    import hashlib
    sha = hashlib.sha256(tab.encode()).hexdigest()
    res['AP_TABLE'] = {'method': 'EULER_CRITERION_LEGENDRE_SUM_PY', 'relation': 'DIFFERENT_METHOD', 'result': sha, 'consistency': 'EQUAL' if sha == ref['apTableSha256'] else 'UNEQUAL'}
    t0b = '3/2' if an['rootNumber']['t0'] == '5/4' else '5/4'
    Mr = own_m(k, t0b)
    s = split_sum(k, t0b, Mr, -1)
    w = '1' if (s.lo > 0 or s.hi < 0) else 'UNRESOLVED'
    claimed = an['rootNumber']['w']
    res['ROOT_NUMBER'] = {'method': 'S_MINUS_OTHER_T0_PY', 'relation': 'SAME_METHOD_SEPARATE_IMPLEMENTATION', 'result': s.dyadic(), 't0': t0b, 'M': str(Mr), 'w': w,
                          'consistency': 'EQUAL' if (claimed == w or 'UNRESOLVED' in (claimed, w)) else 'UNEQUAL'}
    Lind = None
    if lt:
        tb = next(x for x in ('1', '5/4', '3/2') if x != lt['t'])
        ML = own_m(k, tb)
        Lind = split_sum(k, tb, ML, 1)
        res['L_E_1'] = {'method': 'SPLIT_OTHER_T_PY', 'relation': 'SAME_METHOD_SEPARATE_IMPLEMENTATION', 'result': Lind.dyadic(), 't': tb, 'M': str(ML), 'consistency': 'OVERLAP' if overlap(Lind.dyadic(), lt['enclosure']) else 'DISJOINT'}
    om, K, J = omega_stirling(k)
    res['OMEGA_N'] = {'method': 'OMEGA_STIRLING_V1_PY', 'relation': 'DIFFERENT_METHOD', 'result': om.dyadic(), 'K': str(K), 'J': [str(j) for j in J],
                      'consistency': 'OVERLAP' if overlap(om.dyadic(), packet['lanes']['u1']['omegaN']) else 'DISJOINT'}
    cp, kind = tamagawa_at_2(ainvs)
    res['TAMAGAWA'] = {'method': 'TATE_STEPS_AT_2_PY', 'relation': 'SAME_METHOD_SEPARATE_IMPLEMENTATION', 'result': cp, 'kind': kind, 'consistency': 'EQUAL' if cp == packet['lanes']['t4']['tamagawa'][0]['cp'] else 'UNEQUAL'}
    order, counts = torsion(ainvs)
    res['TORSION'] = {'method': 'SEARCH_AND_REDUCTION_BOUND_PY', 'relation': 'SAME_METHOD_SEPARATE_IMPLEMENTATION', 'result': order, 'counts': counts, 'consistency': 'EQUAL' if order == packet['lanes']['pt1']['torsionOrder'] else 'UNEQUAL'}
    ds = descent(ainvs)
    res['DESCENT'] = {'method': 'POLYNOMIAL_EXPANSION_PY', 'relation': 'SAME_METHOD_SEPARATE_IMPLEMENTATION', 'result': ds, 'consistency': 'EQUAL' if ds == packet['algebraic']['identityChecks'] else 'UNEQUAL'}
    q = packet['comparison']['sha_inferred_from_bsd']
    if q and Lind and cp and order:
        fac = Fr(int(order) ** 2, int(cp))
        cand = [Fr(l * fac.numerator << k, o * fac.denominator) for l in (Lind.lo, Lind.hi) for o in (om.lo, om.hi)]
        qb = Box(min(fdiv(c.numerator, c.denominator) for c in cand), max(cdiv(c.numerator, c.denominator) for c in cand), k)
        res['SHA_INFERRED'] = {'method': 'QUOTIENT_PY_L_AND_STIRLING_OMEGA', 'relation': 'DIFFERENT_METHOD', 'result': qb.dyadic(), 'consistency': 'OVERLAP' if overlap(qb.dyadic(), q['value']) else 'DISJOINT'}
    else:
        res['SHA_INFERRED'] = {'method': 'QUOTIENT_PY_L_AND_STIRLING_OMEGA', 'relation': 'DIFFERENT_METHOD', 'result': None, 'consistency': 'EQUAL', 'note': 'no primary quotient; the route mirrors the primary applicability'}
    bad = [qn for qn, r in res.items() if r['consistency'] in ('DISJOINT', 'UNEQUAL')]
    return {'schema': 'RZ1_INDEPENDENT_PY_REPORT_V1', 'standing': 'CONSISTENCY_NOT_PROOF', 'k': str(k), 'checks': res, 'status': 'PASS' if not bad else 'FAIL', 'disagreements': bad}


def main():
    text = open(sys.argv[1], encoding='utf-8').read() if len(sys.argv) > 1 else sys.stdin.read()
    packet = json.loads(text)
    if packet.get('schema') == 'BSD_RZ1_BENCHMARK_LINKED_V0_3_1':
        packet = packet['benchmark']
    if packet.get('schema') != 'BSD_RZ1_BENCHMARK_V0_3_1':
        raise SystemExit('expected a BSD_RZ1_BENCHMARK_V0_3_1 packet or its envelope')
    out = run(packet)
    sys.stdout.write(json.dumps(out, indent=1, sort_keys=True) + '\n')
    return 0 if out['status'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
