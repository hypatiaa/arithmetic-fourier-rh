"""Exact order-class trace and sharp zero fraction for the fair rosette."""
from fractions import Fraction
from functools import cache
from math import gcd, prod


@cache
def factors(n):
    out = []
    p = 2
    while p * p <= n:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        if a:
            out.append((p, a))
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def mu(n):
    f = factors(n)
    return 0 if any(a > 1 for _, a in f) else (-1) ** len(f)


def phi(n):
    return prod((p-1) * p**(a-1) for p, a in factors(n))


def wheels(x):
    q = {}
    for d in range(2, x+1):
        f = factors(d)
        if len(f) == 1:
            q[f[0][0]] = d
    return q


def divisors(q):
    ds = [1]
    for p, power in q.items():
        powers = [1]
        while powers[-1] < power:
            powers.append(powers[-1] * p)
        ds = [d * a for d in ds for a in powers]
    return ds


def trace_test(x):
    q = wheels(x)
    L = prod(q.values())
    M = [0]
    for d in range(1, x+1):
        M.append(M[-1] + mu(d))
    E = [sum(a*(L//q[p]) for p,a in factors(d)) for d in range(1,x+1)]
    coeff = [M[x//d] for d in range(1,x+1)]
    assert len({e % L for e in E}) == x
    diffs = {}
    for a, e in zip(coeff,E):
        for b, f in zip(coeff,E):
            diffs[abs(e-f)] = diffs.get(abs(e-f),0) + a*b
    total = 0
    zero_orders = []
    orders = divisors(q)
    for m in orders:
        trace = 0
        for h, weight in diffs.items():
            k = m//gcd(m,h)
            trace += weight * mu(k) * (phi(m)//phi(k))
        assert trace >= 0
        if trace == 0:
            zero_orders.append(m)
        total += trace
    energy = sum(a*a for a in coeff)
    assert total == L*energy
    return L, len(orders), energy, zero_orders


def zero_fraction(x):
    q = wheels(x)
    span = (Fraction(-1), 0)
    sharp = (Fraction(-1), 0)
    for d in range(1,x+1):
        a = [Fraction(e,q[p]) for p,e in factors(d)]
        bound = sum(a, Fraction(0))
        attained = 1-prod(1-t for t in a)
        if bound > span[0]:
            span = bound,d
        if attained > sharp[0]:
            sharp = attained,d
    return span, sharp


if __name__ == '__main__':
    for x in range(1,25):
        print('trace',x,*trace_test(x))
    for x in (10,100,1000,10000):
        print('maxima',x,*zero_fraction(x))
