import argparse
import math
from array import array
from fractions import Fraction


def coprime_mobius(limit):
    values = array("b", [0]) * (limit + 1)
    values[1] = 1
    primes = []
    composite = bytearray(limit + 1)
    for n in range(2, limit + 1):
        if not composite[n]:
            primes.append(n)
            values[n] = -1
        for p in primes:
            product = n * p
            if product > limit:
                break
            composite[product] = 1
            if n % p == 0:
                break
            values[product] = -values[n]
    values[::2] = array("b", [0]) * (limit // 2 + 1)
    values[::3] = array("b", [0]) * (limit // 3 + 1)
    return values


def count_units(n):
    return (n + 5) // 6 + (n + 1) // 6


def primitive_numerator(n, q):
    """Return 6 q² times the periodic primitive at n / q."""
    r = n % (6 * q)
    if r <= q:
        return -r * r
    if r <= 5 * q:
        return 6 * r * q - 6 * q * q - r * r
    return 12 * r * q - 36 * q * q - r * r


def residual_numerator(x, q):
    """Return 12 x q times the averaged count kernel minus its density."""
    return (
        2 * primitive_numerator(2 * x, q)
        - 6 * primitive_numerator(x, q)
        + primitive_numerator(x, 2 * q)
    )


def verify_kernels():
    for x in range(8, 70):
        for q in range(1, 2 * x + 1):
            exact = sum(
                count_units(n // q) - count_units(n // (2 * q))
                for n in range(x, 2 * x)
            )
            computed = residual_numerator(x, q)
            assert computed == 12 * q * exact - 3 * x * x
            assert abs(computed) <= min(16 * x * q, 24 * q * q)


def direct_tent_numerator(x, values):
    lower = sum(values[n] * (2 * n - x) for n in range(x // 2 + 1, x + 1))
    upper = sum(values[n] * (2 * x - n) for n in range(x + 1, 2 * x))
    return lower + upper


def check(x, values):
    b = math.isqrt(2 * x)
    cutoff = math.isqrt(math.isqrt(x**3))
    active = [(n, values[n]) for n in range(1, b + 1) if values[n]]
    common = math.lcm(*(n for n, _ in active))
    rows = [(n, sign * (common // n)) for n, sign in active]
    density = -3 * x * x * sum(weight for _, weight in rows) ** 2
    small = diagonal = large = 0
    small_count = old_count = 0

    for i, (a, a_weight) in enumerate(rows):
        row_small = row_large = 0
        for j in range(i, len(rows)):
            other, other_weight = rows[j]
            q = a * other
            multiplicity = 1 if i == j else 2
            if q <= b:
                old_count += multiplicity
            r_weight = multiplicity * other_weight * residual_numerator(x, q)
            if q <= cutoff:
                small_count += multiplicity
                row_small += r_weight
            elif i == j:
                diagonal -= a_weight * r_weight
            else:
                row_large += r_weight
        small -= a_weight * row_small
        large -= a_weight * row_large

    direct = direct_tent_numerator(x, values)
    square = common * common
    denominator = 12 * x * square
    assert density + small + diagonal + large == 12 * square * direct
    assert abs(diagonal) <= Fraction(4 * b, 3) * denominator
    triangular_count = sum(cutoff // a for a in range(1, b + 1))
    assert abs(small) <= Fraction(2 * cutoff * triangular_count, x) * denominator
    components = [Fraction(value, denominator) for value in (density, small, diagonal, large)]
    return (x, b, cutoff, old_count, small_count, Fraction(direct, x), *components)


def main():
    parser = argparse.ArgumentParser(description="Check the signed averaged Möbius band decomposition.")
    parser.add_argument("x", type=int, nargs="*", default=[73, 1_000, 10_000, 100_000, 1_000_000])
    args = parser.parse_args()
    if min(args.x) < 8:
        parser.error("All cutoffs must be at least 8.")
    verify_kernels()
    values = coprime_mobius(2 * max(args.x))
    print("X,B,K,active_pairs_through_B,active_pairs_through_K,U,density,small,remaining_diagonal,remaining_offdiag")
    for x in args.x:
        row = check(x, values)
        print(",".join(str(item) for item in row[:5]) + "," + ",".join(f"{float(item):.9f}" for item in row[5:]))


if __name__ == "__main__":
    main()
