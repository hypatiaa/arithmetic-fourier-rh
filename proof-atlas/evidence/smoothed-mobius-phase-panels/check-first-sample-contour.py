from sage.all import QQ, RealBallField, ComplexBallField
from math import factorial
import sys

R = RealBallField(176)
C = ComplexBallField(176)
i = C(0, 1)
pi = R.pi()
t = R(12000701331193) / 4
a = R(1382017) / 2
s = C(QQ(61) / 50, t)
reflected = C(QQ(-11) / 50, t)
step = QQ(1) / 128
radius = QQ(1) / 8
bound = 10**15
degree = 48
half_count = 768

# The phase estimate and the two modulus bounds underlying the Cauchy estimate.
assert abs(t - 2*pi*a*a) / a < 1
assert 2*pi < R(QQ(63) / 10)
assert QQ(3)/2 * (QQ(1382017)/2 + 2 +
                  QQ(63)/10 * 10 * (QQ(1382017)+10)) < 200*(QQ(1382017)/2-10)
assert 128*R(25).exp() < bound
assert 64*(-R(77)).exp() < R(2)**(-71)
assert 64*(-R(72)).exp() < R(2)**(-66)
# Remainder in the real-parametrized integral, before the factor 1+i.
remainder = 48 * bound * QQ(factorial(degree)) / (6 * radius / step)**degree
assert remainder < QQ(43) / 10**19
# Each endpoint-pair term is at most 8*h*Medge/6, so their sum is <=32*h*Medge.
endpoint = 32 * step * QQ(1)/2**71
truncation = QQ(1)/2**66
contour_error = QQ(3)/2*(remainder+endpoint)+truncation
assert contour_error < QQ(7)/10**18

def short_grid():
    lsum, rsum = C(0), C(0)
    for j in range(-half_count, half_count + 1):
        w = R(j)/128
        z = a+(1+i)*w
        logz = z.log()
        exp_phase = -s*logz+pi*i*z*z
        weighted = exp_phase.exp()/(2*i*(pi*z).sin())
        if abs(j) == half_count:
            weighted /= 2
        lsum += weighted
        rsum += weighted*((s-reflected)*logz).exp()
    return (1+i)*lsum/128, (1+i)*rsum/128

left, right = short_grid()
chi = C(pi)**(s-QQ(1)/2) * (((1-s)/2).gamma()/(s/2).gamma())
factor = 1-C(3)**(-s)
assert abs(chi) < 1 and abs(factor) < 2
raw_correction = -left-chi*right.conjugate()
weighted = raw_correction*factor
weighted_error = 4*contour_error
assert weighted_error < QQ(28)/10**18

print("Nodes per contour:", 2*half_count+1)
print("Left quadrature:", left)
print("Reflected quadrature:", right)
print("Chi:", chi)
print("Chi norm:", abs(chi))
print("Raw correction quadrature:", raw_correction)
print("Euler-weighted correction quadrature:", weighted)
print("Euler-weighted quadrature error upper bound:", R(weighted_error))

if "--sample-sums" in sys.argv:
    nmax = 691008
    saddle2 = t / (2*pi)
    assert nmax**2 < saddle2 < (nmax+1)**2
    direct_sum = C(0)
    reflected_sum = C(0)
    for n in range(1, nmax+1):
        logn = R(n).log()
        term = (-s*logn).exp()
        direct_sum += term
        reflected_sum += term*((s-reflected)*logn).exp()
    sample = factor*(direct_sum + chi*reflected_sum.conjugate()) + weighted
    center = C(QQ(737050216880)/10**12, QQ(54136478228)/10**12)
    distance = abs(sample-center) + R(weighted_error)
    assert distance < R(QQ(1)/10**11)
    print("Short-sum terms per contour:", nmax)
    print("Full sample center ball:", sample)
    print("Distance to Lean disk center, including contour error:", distance.upper())
