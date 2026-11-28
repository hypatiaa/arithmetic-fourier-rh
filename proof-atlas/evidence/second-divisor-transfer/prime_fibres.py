"""Whole-shell prime fibre witness and interval-certified restricted diagonal."""
import json
from math import isqrt
from sage.all import RealBallField,QQ,prime_range
from reduced_windows import WINDOWS,smallK

R=RealBallField(160)
Z=R.pi()**2/6

def bounds(v):
    return [int((v.lower()*10**8).floor()),int((v.upper()*10**8).ceil())]

def study(B,lo,hi):
    ts=B*B
    te=(B+1)**2-1
    primes=[int(p) for p in prime_range(isqrt(te//17)+1,B//4+1) if 17*p*p>te]
    P=len(primes)
    assert primes and 4*max(primes)<=B and 17*min(primes)**2>te
    assert 2*max(primes)<=B//2 and 3*min(primes)>B//2 and 3*(B//2+1)*3*min(primes)>te
    assert 5*min(primes)>B and all(p>3 for p in primes)
    h=smallK(16)-2*smallK(8)-2*smallK(5)+smallK(4)+2*smallK(2)+smallK(1)
    assert h==-QQ(567299)/720720
    Q=P*P*h
    old=QQ(5)*P*P/2
    f=Z*(1+QQ(1)/4+QQ(1)/9)*sum((1/R(p)**2 for p in primes),R(0))
    c=P*(smallK(16)+smallK(4)+smallK(1))
    def report(a,b):
        ds=f*R(a).union(R(b))-R(c)
        return dict(cutoffs=[a,b],diagonal_e8=bounds(ds),minus_Q_minus_diagonal_e8=bounds(-R(Q)-ds))
    return dict(B=B,P=P,first_prime=primes[0],last_prime=primes[-1],
                Q=str(Q),first_completed_squares=str(old),reduced_after_first=str(Q-old),
                whole_shell=report(ts,te),window=report(lo,hi))

if __name__=='__main__':
    print(json.dumps([study(*x) for x in WINDOWS],indent=2))
