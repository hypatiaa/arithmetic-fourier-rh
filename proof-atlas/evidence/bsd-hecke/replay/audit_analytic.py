"""Independent rational enclosure for the decisive 37a1 analytic claims.

No interval package or code from the submitted note is imported. The bounds
are intentionally coarse: they certify nonvanishing, not displayed digits.
"""

from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def scale(a, q):
    return (q * a[0], q * a[1]) if q >= 0 else (q * a[1], q * a[0])


def mulpos(a, b):
    assert a[0] >= 0 and b[0] >= 0
    return a[0] * b[0], a[1] * b[1]


def coarsen(a, places):
    """Enlarge a rational interval to a fixed decimal mesh."""
    den = 10**places
    low = a[0]*den
    high = a[1]*den
    return F(low.numerator//low.denominator,den), F(-(-high.numerator//high.denominator),den)


def atan_inv(q, terms=25):
    """Alternating arctan(1/q), bounded by its first omitted term."""
    assert q > 1
    s = F(0)
    for k in range(terms):
        s += (-1)**k * F(1, (2*k + 1) * q**(2*k + 1))
    rem = F(1, (2*terms + 1) * q**(2*terms + 1))
    return (s, s + rem) if terms % 2 == 0 else (s - rem, s)


# Machin: pi/4 = 4 atan(1/5) - atan(1/239).
pi = coarsen(scale(sub(scale(atan_inv(5), 4), atan_inv(239)), 4),14)
assert F(314, 100) < pi[0] < pi[1] < F(315, 100)


def sqrt_int(q, decimal_places=26):
    """Square-root brackets at an exact decimal mesh."""
    assert q > 0
    den = 10**decimal_places
    lo_n = isqrt(q * den * den)
    return F(lo_n, den), F(lo_n + 1, den)


sqrt37 = coarsen(sqrt_int(37),14)
c = coarsen((2*pi[0]/sqrt37[1], 2*pi[1]/sqrt37[0]),12)
assert c[0] > 1


def log_atanh(q, terms=60):
    """log(q) via a positive atanh series with a geometric tail."""
    assert q >= 1
    k = 0
    y = q
    while y >= 2:
        y /= 2
        k += 1

    def core(v):
        z = (v - 1) / (v + 1)
        s = sum((2*z**(2*j+1) / (2*j+1) for j in range(terms)), F(0))
        rem = 2*z**(2*terms+1) / ((2*terms+1)*(1-z*z))
        return s, s + rem

    l2 = core(F(2))
    ly = core(y)
    return k*l2[0] + ly[0], k*l2[1] + ly[1]


# The integral bounds for harmonic numbers give
# 1/(2(m+1)) < H_m - log(m) - gamma < 1/(2m).
m = 1000
harm = sum((F(1, k) for k in range(1, m+1)), F(0))
logm = log_atanh(F(m))
gamma = coarsen((harm - logm[1] - F(1, 2*m), harm - logm[0] - F(1, 2*(m+1))),6)
assert F(57, 100) < gamma[0] < gamma[1] < F(59, 100)


def expneg(q):
    """e^-q by reciprocal positive Taylor bounds for e^q."""
    assert q >= 0
    K = max(90, 3*((q.numerator + q.denominator-1)//q.denominator) + 30)
    term = F(1)
    s = term
    for k in range(1, K+1):
        term *= q/k
        s += term
    nxt = term*q/(K+1)
    rem = nxt/(1-q/F(K+2))
    assert rem >= 0
    return 1/(s+rem), 1/s


def expneg_interval(x):
    return expneg(x[1])[0], expneg(x[0])[1]


def e1_exact_arg(q):
    """E1(q) for rational q>0, with alternating-series remainder."""
    assert q > 0
    K = max(90, 2*((q.numerator+q.denominator-1)//q.denominator) + 30)
    term = F(1)
    s = F(0)
    for k in range(1, K+1):
        term *= q/k  # q^k/k!
        s += (-1)**(k+1)*term/k
    nxt = term*q/(K+1)**2
    # From k=K+1 onward, magnitudes decrease because K>=2q+30.
    assert F(K+1) > q
    logq = log_atanh(q)
    center = (-gamma[1]-logq[1]+s, -gamma[0]-logq[0]+s)
    return center[0]-nxt, center[1]+nxt


def e1_interval(x):
    # E1 is decreasing on (0,infinity).
    return e1_exact_arg(x[1])[0], e1_exact_arg(x[0])[1]


def count_points_mod(p):
    return 1 + sum((y*y+y-x*x*x+x) % p == 0 for x in range(p) for y in range(p))


def primes_upto(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]


M = 30
ap = {p:p+1-count_points_mod(p) for p in primes_upto(M)}
ap[37] = 37+1-count_points_mod(37)
assert ap[37] == -1


def coeff(n):
    result = 1
    k = n
    for p in primes_upto(n):
        if k % p:
            continue
        e = 0
        while k % p == 0:
            k //= p
            e += 1
        a0, a1 = 1, ap[p]
        if e == 1:
            pp = a1
        else:
            for j in range(2,e+1):
                a0, a1 = a1, ap[p]*a1-p*a0
            pp = a1
        result *= pp
    assert k == 1
    return result


an = [0]+[coeff(n) for n in range(1,M+1)]
assert an[1:21] == [1,-2,-3,2,-2,6,-1,0,6,4,-5,-6,-2,2,6,-4,0,-12,0,-4]
assert all(abs(an[n]) <= n*n for n in range(1,M+1))


# From the Mellin functional equation, S_+(t) is independent of t if w=+1.
# Each omitted term is <= n r^n; c/t >= 1/2 for t=1,2, and
# exp(-1/2)<2/3. Bound both exponential halves by the same geometric tail.
r = F(2,3)
root_tail = 2*F(M+1)*r**(M+1)/(1-r)**2


def splus(t):
    total = (F(0),F(0))
    for n in range(1,M+1):
        x1 = scale(c,F(n*t))
        x2 = scale(c,F(n,t))
        term = add(expneg_interval(x1), expneg_interval(x2))
        total = add(total,scale(term,F(an[n],n)))
    return total[0]-root_tail, total[1]+root_tail


sp1, sp2 = splus(1),splus(2)
root_diff = sub(sp1,sp2)
assert root_diff[0] > 0  # rules out w=+1, hence w=-1.


# With w=-1, L'(1)=2 sum_{n>=1} (a_n/n) E1(c n).
# For c>1, E1(c n)<=e^-cn/(c n)<2^-n/n.  |a_n|<=n^2
# (elementary bound from point counts and Euler recurrence), so the omitted
# two-sided tail is <2 sum_{n>M} 2^-n = 2^(1-M).
lpsum = (F(0),F(0))
for n in range(1,M+1):
    lpsum = add(lpsum,scale(e1_interval(scale(c,F(n))),F(2*an[n],n)))
lp_tail = F(1,2**(M-1))
lp = lpsum[0]-lp_tail, lpsum[1]+lp_tail
assert F(3,10) < lp[0] < lp[1] < F(31,100)


# Independent, deliberately coarse period bound from the AGM formula.
# The roots of 4x^3-4x+1 lie in (-6/5,-1), (1/5,3/10), (4/5,9/10).
# Therefore a0=sqrt(e1-e3)<sqrt(21/10)<3/2 and AGM<=a0.
# The total period is 2*pi/AGM, hence Omega>4*pi/3>4.
def cubic(q):
    return 4*q*q*q-4*q+1


assert cubic(F(-6,5))<0<cubic(F(-1))
assert cubic(F(1,5))>0>cubic(F(3,10))
assert cubic(F(4,5))<0<cubic(F(9,10))
assert F(21,10)<F(9,4)
omega_lower = 4*pi[0]/3
assert omega_lower > 4


# The exact height certificate in audit_exact.py gives hhat(P)>0.05.
# Consequently 0 < L'/(Omega*hhat(P)) < .31/(4*.05) = 31/20 < 2.
assert lp[0]>0 and lp[1]/(4*F(5,100))<2


def dec_bracket(a, places=8):
    den=10**places
    low=a[0]*den
    high=a[1]*den
    low_i=low.numerator//low.denominator
    high_i=-(-high.numerator//high.denominator)
    return f'{F(low_i,den)}', f'{F(high_i,den)}'


result = {
    'method':'standard-library exact fractions with proved rational tails',
    'coefficient_count':M,
    'a_37':ap[37],
    'pi_bracket':dec_bracket(pi,12),
    'gamma_bracket':dec_bracket(gamma,8),
    'c_bracket':dec_bracket(c,12),
    'S_plus_1_bracket':dec_bracket(sp1,6),
    'S_plus_2_bracket':dec_bracket(sp2,6),
    'S_plus_difference_bracket':dec_bracket(root_diff,6),
    'root_number_conclusion':'w=-1 given modularity and Mellin functional equation',
    'Lprime_bracket':dec_bracket(lp,6),
    'Lprime_conclusion':'positive; analytic rank exactly one',
    'period_lower_bracket':dec_bracket((omega_lower,omega_lower),6),
    'bsd_quotient_bound':'0 < quotient < 31/20 < 2, assuming rank one and the period/height conventions',
    'conditional_Sha':'if BSD leading-term formula holds, order is 1',
}
out=Path(__file__).with_name('AUDIT_ANALYTIC.json')
out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
print(json.dumps(result,sort_keys=True))
