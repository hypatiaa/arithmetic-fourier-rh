"""Exact signed check against the literal positive Farey fractions."""
from fractions import Fraction
from math import gcd


def check(order=40):
    anchors = (1, 3, 5, 7)
    fractions = [Fraction(a, b) for b in range(1, order + 1)
                 for a in range(1, b + 1) if gcd(a, b) == 1]
    errors = {a: sum(x <= Fraction(a, 8) for x in fractions)
              - len(fractions) * Fraction(a, 8) for a in anchors}
    # Invert the constant-one divisor sum, keeping the signed coefficients.
    mu = [0] * (order + 1)
    for k in range(1, order + 1):
        mu[k] = int(k == 1) - sum(mu[d] for d in range(1, k) if k % d == 0)
    mertens = [sum(mu[:k + 1]) for k in range(order + 1)]
    energies = []
    for at_three in (1, -1):
        for at_five in (1, -1):
            char = dict(zip(anchors, (1, at_three, at_five, at_three * at_five)))
            coeff = sum(errors[a] * char[a] for a in anchors) / 4
            sectors = {g: Fraction(0) for g in (1, 2, 4, 8)}
            for k in range(1, order + 1):
                row = -sum(Fraction((k*a) % 8, 8) * char[a] for a in anchors) / 4
                sectors[gcd(k, 8)] += mertens[order // k] * row
            assert sum(sectors.values()) == coeff
            energies.append(coeff**2)
            if order in (40, 84) and (at_three, at_five) == (-1, 1):
                separate = sum(x*x for x in sectors.values())
                expected = (Fraction(1, 4), -1) if order == 40 else (-Fraction(1, 4), -Fraction(1, 2))
                assert tuple(sectors.values()) == (*expected, 0, 0)
                assert coeff**2 == Fraction(9, 16)
                print(f"lift of chi4 at N={order}, q=8:", sectors, "coefficient", coeff,
                      "combined", coeff**2, "separate", separate, "cross", coeff**2-separate)
    assert sum(energies) == sum(y*y for y in errors.values()) / 4


if __name__ == "__main__":
    for order in range(41):
        check(order)
    check(84)
    print("Literal ranks, all four characters, and Parseval agree for N=0..40 and N=84.")
