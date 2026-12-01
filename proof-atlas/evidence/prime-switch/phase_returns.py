"""Certify continued-fraction near-returns of the two Mellin frequencies."""
from fractions import Fraction


def log_bounds(n, d, terms=14):
    z = Fraction(n-d, n+d)
    assert 0 < z < 1
    lo = 2*sum(z**(2*j+1)/(2*j+1) for j in range(terms))
    remainder = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lo, lo+remainder


def returns():
    u0, u1 = log_bounds(77, 73)
    v0, v1 = log_bounds(143, 139)
    lo, hi = u0/v1, u1/v0
    a, b = lo, hi
    h0, h1, k0, k1 = 0, 1, 1, 0
    for _ in range(9):
        q = int(a)
        assert q == int(b)
        h0, h1 = h1, q*h1+h0
        k0, k1 = k1, q*k1+k0
        error = max(abs(k1*lo-h1), abs(k1*hi-h1))
        # pi < 22/7. The rational chord bound is rigorous, rounded up for display.
        chord_bound = Fraction(44, 7)*error
        units = -(-chord_bound.numerator*10**9 // chord_bound.denominator)
        print(q, h1, k1, "chord <=", f"{units//10**9}.{units%10**9:09d}")
        a, b = 1/(b-q), 1/(a-q)


if __name__ == "__main__":
    returns()
