"""Exact F19 order-six and order-nine spectra and gearbox address checks. Python standard library."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, lcm

q = 19
group = range(1, q)
pairs = list(product(range(18), repeat=2))
logs = {pow(2, j, q): j for j in range(18)}
assert len(logs) == 18

def mobius(n):
    sign = 1
    for p in range(2, n + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
    return sign

def lift(n):
    return [(d, mobius(n // d)) for d in range(1, n + 1)
            if n % d == 0 and mobius(n // d)]

@cache
def weight(x, y, z, w):
    total = F(0)
    for (a,i), (b,j), (c,k), (d,l) in product(*map(lift, (x,y,z,w))):
        # E[Z(A) conjugate(Z(B))] = gcd(A,B)^2 / (A B).
        A, B = a*c, b*d
        total += F(i*j*k*l*gcd(A,B)**2, A*B)
    return total

zero = (0,) * 6
one = (1, 0, 0, 0, 0, 0)
def add(a, b):
    return tuple(x+y for x,y in zip(a,b))
def scale(a, k):
    return tuple(k*x for x in a)
def multiply(a, b):
    v = [0]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    for k in range(10, 5, -1):
        v[k-3] += v[k]
        v[k-6] -= v[k]
    return tuple(v[:6])

roots = [one]
zeta = (0,1,0,0,0,0)
for _ in range(18):
    roots.append(multiply(roots[-1], zeta))
assert roots[18] == one

def collect(spectrum, base, value):
    spectrum[base] = add(spectrum.get(base, zero), value)
def trim(spectrum):
    return {b:w for b,w in spectrum.items() if w != zero}
def power_sum(spectrum, denominator, m):
    value = zero
    for base, coefficient in spectrum.items():
        term = coefficient
        for _ in range(m):
            term = multiply(term, base)
        value = add(value, term)
    assert not any(value[1:])
    return F(value[0], denominator)

# P_i(v) = 2 Re(zeta^i), v = 2 cos(pi/9); v^3 = 3v+1.
polys = [(2,0,0), (0,1,0)]
for i in range(2,6):
    a,b,c = polys[-1]
    polys.append(tuple(x-y for x,y in zip((c,a+3*c,b), polys[-2])))
lo, hi = F(187938,100000), F(187939,100000)
assert lo**3-3*lo-1 < 0 < hi**3-3*hi-1
for _ in range(48):
    mid = (lo+hi)/2
    if mid**3-3*mid-1 < 0:
        lo = mid
    else:
        hi = mid

def real_sign(w):
    conjugate = zero
    for i,c in enumerate(w):
        conjugate = add(conjugate, scale(roots[-i % 18], c))
    assert w == conjugate
    p = [sum(c*polys[i][k] for i,c in enumerate(w)) for k in range(3)]
    lower = sum(c*(lo if c >= 0 else hi)**i for i,c in enumerate(p))
    upper = sum(c*(hi if c >= 0 else lo)**i for i,c in enumerate(p))
    assert lower > 0 or upper < 0
    return 1 if lower > 0 else -1

def jacobi_base(j, k):
    base_sum = zero
    for r in range(1,18):
        s = (-1-r) % q
        base_sum = add(base_sum, roots[(j*logs[r]+k*logs[s]) % 18])
    return scale(base_sum, -q)

bases = {jk:jacobi_base(*jk) for jk in pairs if jk != (0,0)}
assert one not in bases.values() and zero not in bases.values()


obstructions = ((-57,0,0,-38,0,0), (-95,0,0,38,0,0))
norms = (
    lambda a: a % 19,
    lambda a,b: (a*a-2*b*b) % 19,
    lambda a,b,c: (a**3+2*b**3+4*c**3-6*a*b*c) % 19,
)

def make_weights(X):
    support = range(1, X+1)
    return {(a,b): sum((weight(a*z % q, y, z, b*y % q)
                        for z in support for y in support
                        if a*z % q in support and b*y % q in support), F(0))
            for a,b in product(group, repeat=2)}

def fourier_entries(W, den):
    entries = {}
    for j,k in pairs:
        counts = [0]*18
        for (a,b), value in W.items():
            counts[(-j*logs[a]-k*logs[b]) % 18] -= int(den*value)
        entries[j,k] = tuple(sum(c*r[i] for c,r in zip(counts, roots)) for i in range(6))
    return entries


@cache
def phase_base(j, k, index):
    return multiply(bases.get((j,k), one), roots[index % 18])

def line_spectrum(entries, d, a, b):
    spectrum = {}
    for (j,k), w in entries.items():
        key = phase_base(j,k, ((18//d)*(a*j+b*k)) % 18)
        collect(spectrum, key, w)
    return trim(spectrum)

def orbit_spectrum(entries, d):
    # Coefficients are scaled by d. The character map has image of size
    # d/g and sends an equal number of (a,b) to each phase in its image.
    spectrum = {}
    for (j,k), w in entries.items():
        g = gcd(d,gcd(j,k))
        size = d//g
        for i in range(size):
            collect(spectrum, phase_base(j,k,i*(18//size)), scale(w,g))
    return trim(spectrum)

sign = cache(real_sign)
def positives(spectrum):
    return sum(sign(w)>0 for w in spectrum.values())

def probe(X, d, W, H, av, lines, D):
    u = pow(2,18//d,q)
    for m,norm in enumerate(norms,1):
        Q = q**m
        f = (Q-1)//18
        hist = Counter()
        for v in product(range(q), repeat=m):
            r = norm(*v)
            s = norm(-1-v[0], *(-x for x in v[1:]))
            if r and s:
                hist[r,s] += 1
        assert sum(hist.values()) == Q-2
        values = []
        for (a,b), section in lines.items():
            h, k = pow(u,a*m,q), pow(u,b*m,q)
            weighted = sum(n*W[h*r % q,k*s % q] for (r,s),n in hist.items())
            values.append(Q*weighted-f*f*H)
            assert values[-1] == power_sum(section,D,m)
        assert sum(values)/len(values) == power_sum(av,d*D,m)
    print("direct counts passed", X, d, "degrees 1-3")

def check_sixfold_sources():
    for base in obstructions:
        twins = (base,scale(base,-1))
        sources = set()
        for j,k in pairs:
            size = 6//gcd(6,gcd(j,k))
            possible = {phase_base(j,k,i*(18//size)) for i in range(size)}
            if possible.intersection(twins):
                assert possible == set(twins)
                sources.add((j,k))
        old = {jk for jk in pairs if bases.get(jk,one)==base}
        assert sources == old and len(old)==6

check_sixfold_sources()
for d in (6,9):
    u = pow(2,18//d,q)
    assert len({pow(u,a,q) for a in range(d)}) == d
for X in range(1,19):
    W = make_weights(X)
    H = sum(W.values())
    den = lcm(*(w.denominator for w in W.values()))
    D = 324*den
    entries = fourier_entries(W,den)
    for d in (6,9):
        av = orbit_spectrum(entries,d)
        combined = {}
        lines = {}
        clean = []
        for a,b in product(range(d),repeat=2):
            spec = line_spectrum(entries,d,a,b)
            lines[a,b] = spec
            assert spec[one] == scale(one,-H*D/324)
            if positives(spec)==0:
                clean.append((a,b))
            for key,w in spec.items():
                collect(combined,key,w)
        assert trim(combined) == {key:scale(w,d) for key,w in av.items()}
        assert av[one] == scale(one,-H*d*D/324)
        assert av[obstructions[0]] == av[obstructions[1]]
        count = positives(av)
        assert len(av) == {6:137,9:151}[d]
        assert count == (([0]*15+[4,16,30])[X-1] if d==6 else 0)
        if X == 16:
            c = F(112720862071,333923990400)
            assert H/324 == F(2203319512579,1314825712200)
            assert set(clean) == (set() if d==6 else {(4,5),(5,4)})
            for base in obstructions:
                assert lines[0,0][base] == scale(one,c*D)
                if d==6:
                    assert av[base] == av[scale(base,-1)] == scale(one,c*d*D/2)
                    for spec in lines.values():
                        assert add(spec.get(base,zero),spec.get(scale(base,-1),zero)) == scale(one,c*D)
                else:
                    assert av[base] == scale(one,-F(105412331988503,252446536742400)*d*D)
        if d == 9 and X >= 16:
            for N,expected in [(9,(9,0,0,28)),(6,(27,0,0,24)),(2,(81,0,0,0))]:
                addresses = Counter(((N*t-h)%d,(N*t+h)%d) for t,h in product(range(d),repeat=2))
                assert len(addresses)==expected[0] and len(set(addresses.values()))==1
                reached = {}
                for addr,count_addr in addresses.items():
                    for base,w in lines[addr].items():
                        collect(reached,base,scale(w,count_addr))
                assert positives(trim(reached))==expected[X-15]
                assert reached[one]==scale(one,-H*D*81/324)
        if X in (17,18):
            assert not clean
        if X in (16,18):
            probe(X,d,W,H,av,lines,D)
        print(X,d,len(av),count,len(clean),positives(lines[1,d-1]))
