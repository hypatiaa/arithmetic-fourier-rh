"""Exact disjoint opposite-parity pairs on the prime-to-six denominator band."""
from itertools import accumulate
from math import isqrt


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


def partition(x, y):
    assert x >= 1 and y >= 3
    floor_root = isqrt(x)
    a_min = floor_root + (floor_root**2 < x)
    small = [p for p in range(5, y + 1) if prime(p)]
    # Every squarefree denominator prime to six has a unique such smooth part.
    labels = [(1, 1)]
    for p in small:
        labels.extend([(a*p, -mu) for a, mu in labels if a*p <= x])
    labels = sorted((a, mu) for a, mu in labels if a >= a_min)
    cap = x // a_min
    mobius = [1] * (cap + 1)
    mobius[0] = 0
    for p in range(2, cap + 1):
        if prime(p):
            for m in range(p, cap + 1, p):
                mobius[m] *= -1 if p > y else 0
            for m in range(p*p, cap + 1, p*p):
                mobius[m] = 0
    signed = list(accumulate(mobius))
    mass = list(accumulate(map(abs, mobius)))

    def block(a, mu):
        lo, hi = x // (2*a), x // a
        return mu * (signed[hi] - signed[lo]), mass[hi] - mass[lo]

    i = high_unmatched = matched = endpoint = endpoint_mass = 0
    while i < len(labels):
        a, sign = labels[i]
        v, n = block(a, sign)
        if i+1 < len(labels) and labels[i+1][1] == -sign:
            b, other = labels[i+1]
            w, m = block(b, other)
            lo, hi = x//(2*a), x//b
            inside = mass[hi]-mass[lo] if lo < hi else 0
            matched += inside
            endpoint += v+w
            endpoint_mass += n+m-2*inside
            i += 2
        else:
            high_unmatched += v
            i += 1
    upper = cap + x//(2*a_min)
    assert abs(endpoint) <= endpoint_mass <= upper
    return matched, endpoint_mass, endpoint, high_unmatched, upper


def direct_peak(x, cutoffs):
    """Independent segmented factorization of every denominator in the actual band."""
    import numpy as np
    primes = [p for p in range(2, isqrt(x)+1) if prime(p)]
    minimum = isqrt(x) + (isqrt(x)**2 < x)
    sums = {y: [0, 0] for y in cutoffs}
    for lo in range(x//2+1, x+1, 500_000):
        numbers = np.arange(lo, min(lo+500_000, x+1), dtype=np.int64)
        residue = numbers.copy()
        mu = ((numbers % 2 != 0) & (numbers % 3 != 0)).astype(np.int8)
        cores = {y: np.ones(numbers.size, dtype=np.int64) for y in cutoffs}
        for p in primes:
            first = (-lo) % p
            residue[first::p] //= p
            mu[first::p] *= -1
            mu[(-lo) % (p*p)::p*p] = 0
            for y in cutoffs:
                if 5 <= p <= y:
                    cores[y][first::p] *= p
        mu[residue > 1] *= -1
        for y in cutoffs:
            low = cores[y] < minimum
            sums[y][0] += int(mu[low].sum())
            sums[y][1] += int(mu[~low].sum())
    for y, (low, high) in sums.items():
        _, _, endpoint, singles, _ = partition(x, y)
        assert high == endpoint + singles
        assert low + high == -2739
        print("Independent peak check", y, "low", low, "high", high)


if __name__ == "__main__":
    # Published excursion checkpoints from the 5-switch scan.
    for x, v in [(68226537, 0), (73791943, -2739), (77774198, 0)]:
        for y in [31, 47, 97]:
            paired, boundary_mass, boundary, singles, upper = partition(x, y)
            print(x, y, paired, boundary_mass, boundary, singles, v-boundary-singles, upper)
    direct_peak(73791943, [31, 47, 97])
