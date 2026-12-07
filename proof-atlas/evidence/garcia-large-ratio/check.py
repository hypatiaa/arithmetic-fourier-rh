"""Exact higher-ratio sums by Möbius inversion on the common divisor."""

import argparse
from collections import defaultdict
from math import gcd


def mobius_sieve(limit):
    mu = [0] * (limit + 1)
    spf = [0] * (limit + 1)
    mu[1] = 1
    primes = []
    for n in range(2, limit + 1):
        if not spf[n]:
            primes.append(n)
            spf[n] = n
            mu[n] = -1
        for p in primes:
            if n * p > limit:
                break
            spf[n * p] = p
            if n % p == 0:
                break
            mu[n * p] = -mu[n]
    return mu, spf


def squarefree_divisors(k, spf):
    divisors = [1]
    while k > 1:
        p = spf[k]
        divisors += [p * d for d in divisors]
        k //= p
    return divisors


def invert_gcd(x, y, mu, spf):
    assert y >= 1
    layers = defaultdict(int)
    absolute_cells = 0
    for k in range(1, x + 1, 2):
        if k % 3 == 0 or mu[k] == 0:
            continue
        lower, upper = x // (2 * k), x // k
        prefix = [0]
        for m in range(lower + 1, upper + 1):
            term = mu[m] if gcd(m, 6 * k) == 1 else 0
            prefix.append(prefix[-1] + term)
        full_square = prefix[-1] ** 2
        for ell in squarefree_divisors(k, spf):
            end = min(upper, y // ell)
            truncated_square = prefix[max(0, end - lower)] ** 2
            contribution = mu[ell] * (full_square - truncated_square)
            if contribution:
                layers[k // ell] += contribution
                absolute_cells += abs(contribution)
    return {d: h for d, h in layers.items() if h}, absolute_cells


def direct_gcd(x, y, mu):
    band = [n for n in range(x // 2 + 1, x + 1) if mu[n] and gcd(n, 6) == 1]
    result = defaultdict(int)
    for i, r in enumerate(band):
        for q in band[:i]:
            d = gcd(q, r)
            if r // d > y:
                result[d] += 2 * mu[q] * mu[r]
    return {d: h for d, h in result.items() if h}


def integer_cube_root(x):
    low, high = 0, x + 1
    while high - low > 1:
        mid = (low + high) // 2
        if mid**3 <= x:
            low = mid
        else:
            high = mid
    return low


def run(checkpoints):
    mu, spf = mobius_sieve(max(checkpoints))
    checks = 0
    for x in range(2, min(200, len(mu) - 1) + 1):
        for y in {1, 7, 35, integer_cube_root(x), x // 2, x, x + 1}:
            y = max(y, 1)
            layers, _ = invert_gcd(x, y, mu, spf)
            assert layers == direct_gcd(x, y, mu), (x, y)
            checks += 1
    print("Direct gcd-layer checks:", checks, flush=True)
    print("X,Y,V,diagonal,low,high,gcd_layer_l1,inversion_cell_l1", flush=True)
    for x in checkpoints:
        y = integer_cube_root(x)
        layers, absolute_cells = invert_gcd(x, y, mu, spf)
        band = [mu[n] for n in range(x // 2 + 1, x + 1) if gcd(n, 6) == 1]
        v = sum(band)
        diagonal = sum(weight * weight for weight in band)
        high = sum(layers.values())
        low = v * v - diagonal - high
        print(x, y, v, diagonal, low, high, sum(map(abs, layers.values())), absolute_cells,
              sep=",", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", type=int, nargs="*", default=[10_000, 100_000, 1_000_000])
    args = parser.parse_args()
    if min(args.cutoffs) < 2:
        parser.error("cutoffs must be at least two")
    run(args.cutoffs)
