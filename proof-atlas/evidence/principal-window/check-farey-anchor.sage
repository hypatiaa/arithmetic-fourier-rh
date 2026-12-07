from sage.all import *
from bisect import bisect_right
N = 72
mertens = [ZZ(0)]
for n in range(1, N + 1):
    mertens.append(mertens[-1] + moebius(n))
farey = sorted(QQ(a)/b for b in range(1,N+1) for a in range(1,b+1) if gcd(a,b)==1)
checks = 0
composite = 0
for q in list(range(2,25)) + [28,30,35,36,42,45,48,60]:
    phi = euler_phi(q)
    K = CyclotomicField(phi)
    G = DirichletGroup(q, K)
    units = [a for a in range(1,q) if gcd(a,q)==1]
    D = {a:bisect_right(farey,QQ(a)/q)-len(farey)*QQ(a)/q for a in units}
    total = K(0)
    for chi in G:
        direct = sum(D[a]*chi(a).conjugate() for a in units)/phi
        if not chi.is_odd():
            assert direct == 0
            continue
        xi = chi.primitive_character()
        f = xi.modulus()
        Wf = -sum(a*xi(a).conjugate() for a in range(1,f+1))/(f*euler_phi(f))
        actual = K(0)
        for g in divisors(q//f):
            r = q//g
            h = r//f
            W_direct = -sum(a*xi(a).conjugate() for a in range(1,r+1) if gcd(a,r)==1)/(r*euler_phi(r))
            W_factored = QQ(euler_phi(f))/euler_phi(r)*Wf*prod(1-xi(p).conjugate() for p in prime_divisors(h))
            assert W_direct == W_factored
            twist = sum(mertens[N//(g*l)]*xi(l) for l in range(1,N//g+1) if gcd(l,h)==1)
            expanded = sum(moebius(d)*xi(d)*sum(mertens[N//(g*d*j)]*xi(j) for j in range(1,N//(g*d)+1)) for d in divisors(h))
            assert expanded == twist
            actual += W_factored*expanded
            checks += 1
            if h>1: composite += 1
        assert actual == direct
        total += actual*actual.conjugate()
    assert total*QQ(phi)/q == sum(D[a]**2 for a in units)/q
print({"cutoff":N,"denominators":31,"sector_checks":checks,"imprimitive_lower_moduli":composite,"weighted_energy":"PASS"})
