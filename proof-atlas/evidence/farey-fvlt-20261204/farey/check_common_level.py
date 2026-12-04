"""Compare direct full-unit pairings to exact shared-level fibre averages."""
from bisect import bisect_right
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import gcd, isqrt

from check_interference import prefix_mertens


@cache
def units(r):
    return tuple(a for a in range(r) if gcd(a, r) == 1)


def fibre_means(r, d, values):
    result = {b: 0 for b in units(d)}
    for a, val in zip(units(r), values, strict=True):
        result[a % d] += val
    return {b: Fraction(weight * len(units(d)), len(units(r))) for b, weight in result.items()}


@cache
def moment_energy(r,d):
    sums = {b: sum(a for a in units(r) if a % d == b) for b in units(d)}
    squared = sum((sums[b]-sums[-b % d])**2 for b in sums)
    return Fraction(len(units(d))*squared, 4*(r*len(units(r)))**2)


def upper_sqrt(x, scale=10**9):
    """Round a nonnegative square root upward on a rational grid."""
    k = isqrt(x.numerator*scale**2 // x.denominator)
    return Fraction(k + (k*k*x.denominator < x.numerator*scale**2), scale)


def run(n, max_q, block=None):
    mertens = prefix_mertens(n)
    @cache
    def imbalance(y,r,d):
        mass = [0]*d
        for k in range(1,y+1):
            if gcd(k,r) == 1:
                mass[k % d] += mertens[y//k]
        return Fraction(sum(abs(mass[b]-mass[-b % d]) for b in range(d)),2)
    pairs = 0
    observed = diagonal = absolute = majorant = Fraction(0)
    for q in range(1, max_q + 1):
        sectors = {}
        for g in range(1, q+1):
            if q % g:
                continue
            r = q//g
            # Odd part of the deflated g=1 signal at reduced modulus r.
            numer = dict.fromkeys(units(r), 0)
            for h in range(1, n//g+1):
                if gcd(h,r) == 1:
                    for a in numer:
                        u = a*h % r
                        if u:
                            numer[a] += mertens[n//(g*h)]*(r-2*u)
            sectors[g] = {a: Fraction(val, 2*r) for a,val in numer.items()}
        for g,h in combinations_with_replacement(sectors,2):
            r,s = q//g,q//h
            d = gcd(r,s)
            x,y = sectors[g],sectors[h]
            full = 2 * sum(x[a % r]*y[a % s] for a in units(q))/len(units(q))
            left = fibre_means(r,d,x.values())
            right = fibre_means(s,d,y.values())
            shared = 2 * sum(left[b]*right[b] for b in units(d))/len(units(d))
            assert full == shared, (n,q,g,h)
            bound = (2*imbalance(n//g,r,d)*imbalance(n//h,s,d))**2 * moment_energy(r,d)*moment_energy(s,d)
            assert shared**2 <= bound, (n,q,g,h)
            if block is not None and block[0] < q <= block[1]:
                weight = Fraction(len(units(q)),q)
                if g == h:
                    diagonal += weight*full/2
                else:
                    observed += weight*full
                    absolute += weight*abs(full)
                    majorant += weight*upper_sqrt(bound)
            moments = {b: sum(a for a in units(r) if a % d == b) for b in units(d)}
            if all(moments[b] == moments[(-b) % d] for b in units(d)):
                assert all(v == 0 for v in left.values()) and full == 0
            pairs += 1
            if n == 84 and (q,g,h) in ((21,1,7),(24,2,3),(12,1,4)):
                print(f"N={n}, q={q}, (g,h)=({g},{h}), shared={d}, "
                      f"left moments={moments}, cross={shared}, squared bound={bound}")
    if block is not None:
        assert block[1] <= n//4 and observed <= absolute <= majorant
        fractions = sorted(Fraction(a,b) for b in range(1,n+1)
                           for a in range(1,b+1) if gcd(a,b) == 1)
        direct = Fraction(0)
        for q in range(block[0]+1, block[1]+1):
            for a in units(q):
                x = Fraction(a,q)
                direct += (bisect_right(fractions,x)-len(fractions)*x)**2 / q
        assert diagonal+observed == direct
        print(f"N={n}, block={block}, energy={float(diagonal+observed):.5f}, "
              f"diagonal={float(diagonal):.5f}, signed_cross={float(observed):.5f}, "
              f"absolute_cross={float(absolute):.5f}, cross_majorant={float(majorant):.5f}")
    return pairs


if __name__ == "__main__":
    total = sum(run(n,64) for n in (0,1,40,84,128))
    print(f"Exact agreement for {total} sector pairs, including diagonals.")
    small_gcd = extra = distinct = 0
    for q in range(1,65):
        levels = [r for r in range(1,q+1) if q % r == 0]
        for i,r in enumerate(levels):
            for s in levels[:i]:
                d = gcd(r,s)
                distinct += 1
                if d <= 2:
                    small_gcd += 1
                    continue
                profiles = [fibre_means(v,d,units(v)) for v in (r,s)]
                if any(all(p[b] == p[-b % d] for b in p) for p in profiles):
                    extra += 1
    print(f"For q=1..64: {distinct} distinct unordered pairs, {small_gcd} small-gcd "
          f"zeros, {extra} further zeros detected by even moments.")
    for n,block in ((128,(16,32)),(256,(32,64)),(512,(64,128))):
        run(n,block[1],block)
