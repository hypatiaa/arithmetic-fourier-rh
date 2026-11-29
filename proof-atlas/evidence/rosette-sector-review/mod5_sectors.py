"""Exact arithmetic in Z[z]/Phi_20(z), z = exp(2*pi*i/20)."""
from math import gcd


def root(exponent):
    coefficients = [0] * 20
    coefficients[exponent % 20] = 1
    # Phi_20(z) = z^8-z^6+z^4-z^2+1.
    for k in range(19, 7, -1):
        for offset, sign in ((2, 1), (4, -1), (6, 1), (8, -1)):
            coefficients[k-offset] += sign * coefficients[k]
    return tuple(coefficients[:8])


def combine(terms):
    out = [0] * 8
    for weight, exponent in terms:
        value = roots[exponent % 20]
        for k in range(8):
            out[k] += weight * value[k]
    return tuple(out)


def mobius_sieve(limit):
    mu = [1] * (limit + 1)
    prime = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if prime[p]:
            for m in range(p, limit + 1, p):
                prime[m] = False
                mu[m] *= -1
            for m in range(p*p, limit + 1, p*p):
                mu[m] = 0
    return mu


roots = [root(k) for k in range(20)]
units = range(1, 5)
logs = {pow(2, j, 5): j for j in range(4)}


def kloosterman_terms(unit, b):
    return [(1, 4*(pow(unit, -1, 5)*a + b*pow(a, -1, 5))) for a in units]


def gauss_square_terms(j):
    return [(1, 5*j*(logs[a]+logs[v])+4*(a+v)) for a in units for v in units]


for j in range(4):
    magnitude_squared = combine((1, 5*j*(logs[a]-logs[v])+4*(a-v))
                                for a in units for v in units)
    assert magnitude_squared == ((5 if j else 1),) + (0,)*7
    for n in units:
        recovered = combine((w, e+5*j*logs[b]) for b in units for w,e in kloosterman_terms(n, b))
        assert recovered == combine((w, e+5*j*logs[n]) for w,e in gauss_square_terms(j))

limit = 10000
mu = mobius_sieve(limit)
for coprime6 in (False, True):
    # Keep four complex characters as Gaussian integer coordinates.
    re_im = ((1,0), (0,1), (-1,0), (0,-1))
    residues = [0]*5
    character = [[0,0] for j in range(4)]
    for n in range(1,limit+1):
        if n%5 and (not coprime6 or gcd(n,6)==1):
            residues[n%5] += mu[n]
            for j in range(4):
                x,y = re_im[(j*logs[n%5])%4]
                character[j][0] += mu[n]*x
                character[j][1] += mu[n]*y
        if n<=64 or n in (100, 1000, limit):
            for b in units:
                direct = combine((4*residues[r], e) for r in units for _,e in kloosterman_terms(r,b))
                expanded = combine((c,e-5*j*logs[b]+shift) for j in range(4)
                                   for _,e in gauss_square_terms(j)
                                   for c,shift in zip(character[j], (0,5)))
                assert direct==expanded
print('16 exact inverse-transform and 4 Gauss-norm identities passed.')
print('536 forward prefix checks passed, all unit frequencies, with and without the coprime-six mask.')
