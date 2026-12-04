"""Exact mixed odd-sector checks. No complex character approximations are used."""
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
from math import gcd


def prefix_mertens(n):
    mu = [0] * (n+1)
    for k in range(1, n+1):
        mu[k] = (k == 1) - sum(mu[d] for d in range(1, k) if k % d == 0)
    result = [0]
    for value in mu[1:]:
        result.append(result[-1] + value)
    return result


def check_block(n, lo, hi):
    assert 1 <= lo < hi <= n
    mertens = prefix_mertens(n)
    fractions = sorted(Fraction(a, d) for d in range(1, n+1)
                       for a in range(1, d+1) if gcd(a, d) == 1)
    total = diagonal = Fraction(0)
    forced = 0
    for q in range(lo+1, hi+1):
        units = [a for a in range(1, q) if gcd(a,q) == 1]
        divisors = [g for g in range(1, q+1) if q % g == 0]
        vectors = {g: [0]*len(units) for g in divisors}
        for k in range(1,n+1):
            vec = vectors[gcd(k,q)]
            for i,a in enumerate(units):
                residue = (k*a) % q
                if residue:
                    vec[i] += mertens[n//k]*(q-2*residue)
        # Integer coordinates above are scaled by 2q. FAR-25 uses 1/q per anchor.
        scale = 4*q**3
        for i,a in enumerate(units):
            x = Fraction(a,q)
            discrepancy = bisect_right(fractions,x) - len(fractions)*x
            assert sum(vec[i] for vec in vectors.values()) == 2*q*discrepancy
            total += discrepancy**2/q
        diag = sum(v*v for vec in vectors.values() for v in vec)
        diagonal += Fraction(diag,scale)
        cross = 0
        for g,h in combinations(divisors,2):
            term = 2*sum(a*b for a,b in zip(vectors[g],vectors[h]))
            if gcd(q//g,q//h) <= 2:
                assert term == 0
                forced += 1
            cross += term
        assert diag+cross == sum(sum(coords)**2 for coords in zip(*vectors.values()))
    print(f"N={n}, {lo}<q<={hi}, total={total}, diagonal={diagonal}, "
          f"cross={total-diagonal}, small-gcd zero pairs={forced}")


if __name__ == "__main__":
    for n in (64,128,256):
        for lo in (4,8,16,32):
            if 2*lo <= n//4:
                check_block(n,lo,2*lo)
