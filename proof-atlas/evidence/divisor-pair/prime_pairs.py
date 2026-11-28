"""Run with sage -python prime_pairs.py. Counts are integers, estimates use Arb balls."""
from bisect import bisect_right
from math import isqrt
import json
import numpy as np
from sage.all import RealBallField, divisors, QQ

def measure(t):
    b = isqrt(t)
    primes = np.ones(b+1, dtype=bool)
    primes[:2] = False
    for p in range(2,isqrt(b)+1):
        if primes[p]:
            primes[p*p::p] = False
    mu = np.ones(b+1, dtype=np.int8)
    for p in map(int,np.flatnonzero(primes)):
        mu[p::p] *= -1
        if p*p<=b:
            mu[p*p::p*p] = 0
    top = [int(p) for p in np.flatnonzero(primes) if 2*int(p)>b]
    ordered = len(top)*(len(top)-1)
    ball = RealBallField(128)
    zeta2 = ball.pi()**2/6
    recip = [1/ball(p) for p in top]
    square = zeta2*t*sum((int(mu[a])/ball(a) for a in range(1,b+1) if mu[a]),ball(0))**2
    leading = zeta2*t*(sum(recip,ball(0))**2-sum((v*v for v in recip),ball(0)))
    kernel = QQ(0)
    for h in range(1,t//(top[0]**2)+1):
        pairs = sum(bisect_right(top,t//(h*p))-int(h*p*p<=t) for p in top)
        if h==1:
            assert pairs==ordered
        kernel += pairs*sum(1/QQ(r) for r in divisors(h))
    mass = leading-ball(kernel)
    assert mass.lower()>ordered/QQ(4)
    return dict(cutoff=t,base=b,top_primes=len(top),ordered_pairs=ordered,
                prime_mass=str(mass),favorable_square=str(square),
                prime_mass_less_square=str(mass-square))

if __name__=='__main__':
    print(json.dumps([measure(t) for t in (6494029,246928484461)],indent=2))
