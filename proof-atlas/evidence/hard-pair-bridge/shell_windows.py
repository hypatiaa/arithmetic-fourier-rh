"""Enclose the signed quadratic form on full square shells with Sage 10.9."""
from math import isqrt
import json
import numpy as np
from sage.all import QQ, RealBallField, divisors, euler_gamma, moebius

R = RealBallField(128)
SCALE = 10**6
# Whole-window certified enclosures for S_1 at the indicated anchor.
# See the pinned prime-first/SAGE.txt linked in README.md.
ANCHORS = [(6494029, 512, 597, [2548]),
           (246928484461, -35699, -35043, [496918,496919])]

def sieve(limit):
    prime = np.ones(limit+1, dtype=bool)
    prime[:2] = False
    for p in range(2,isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = False
    return [int(p) for p in np.flatnonzero(prime)]

def coefficients(lo, hi, primes):
    """Exact numerator product for every b(n), followed by outward integer division."""
    rem = np.arange(lo,hi+1,dtype=np.int64)
    numer = np.ones(len(rem),dtype=np.int64)
    for p in primes:
        if p*p > hi:
            break
        start = (-lo)%p
        if start >= len(rem):
            continue
        numer[start::p] *= 1-p
        v = rem[start::p]
        v //= p
        while True:
            extra = v%p == 0
            if not extra.any():
                break
            v[extra] //= p
    numer *= np.where(rem>1,1-rem,1)
    # |prod(1-p)| <= n <= hi; convert to Python integers before scaling.
    lower = [(int(x)*SCALE)//n for n,x in enumerate(numer,lo)]
    upper = [-((-int(x)*SCALE)//n) for n,x in enumerate(numer,lo)]
    return np.cumsum(lower,dtype=np.int64), np.cumsum(upper,dtype=np.int64)

def study(anchor, sl, su, shells):
    start,end=shells[0]**2,(shells[-1]+1)**2-1
    primes=sieve(isqrt(end))
    mu=np.ones(shells[-1]+1,dtype=np.int8)
    mu[0]=0
    for p in primes:
        mu[p::p]*=-1
        mu[p*p::p*p]=0
    low,high=coefficients(start,end,primes)
    anchor_i=anchor-start
    results=[]
    for B in shells:
        first,last=B*B,(B+1)**2-1
        ids=np.arange(first-start,last-start+1)
        # For t before the anchor, reverse the direction of the sum bounds.
        ds_l=np.where(ids>=anchor_i,low[ids]-low[anchor_i],high[ids]-high[anchor_i])
        ds_u=np.where(ids>=anchor_i,high[ids]-high[anchor_i],low[ids]-low[anchor_i])
        denom=len(ids)*SCALE
        mslo=R(sl)+R(sum(map(int,ds_l)))/denom
        mshi=R(su)+R(sum(map(int,ds_u)))/denom
        m=int(mu[1:B+1].sum())
        logsum=sum((int(mu[n])*R(n).log() for n in range(1,B+1) if mu[n]),R(0))
        # Every floor(t/a)>=B. Summing the absolute harmonic approximation errors costs <=1.
        arange=m*(R(first).union(R(last)).log()+R(euler_gamma))-logsum+R(-1).union(R(1))
        qlo=2*arange-R(mshi.upper())
        qhi=2*arange-R(mslo.lower())
        k=B//100
        assert 10000*k*k<=first<=last<=11000*k*k
        u=int(mu[62*k+1:63*k+1].sum())
        v=int(mu[75*k+1:76*k+1].sum())
        block2=5*(u+v)**2-3*v*v
        results.append(dict(B=B,cutoffs=[first,last],shell_size=len(ids),anchor=anchor,
            mean_Q_lower=int(qlo.lower().floor()),mean_Q_upper=int(qhi.upper().ceil()),
            band_scale=k,left_mu=u,right_mu=v,twice_band_form=block2))
    return results

def check_exact():
    for B in range(14):
        stop=(B+1)**2
        sigma=[0]+[sum(QQ(1)/k for k in divisors(n)) for n in range(1,stop)]
        kernel=[sum(sigma[:k+1]) for k in range(stop)]
        raw=ramp=0
        for a in range(1,B+1):
            for b in range(1,B+1):
                d=a*b
                sign=moebius(a)*moebius(b)
                raw+=sign*sum(kernel[t//d] for t in range(B*B,stop))
                ramp+=sign*sum(sigma[k]*min(2*B+1,stop-k*d) for k in range(1,(stop-1)//d+1))
        assert raw==ramp

if __name__=='__main__':
    check_exact()
    print(json.dumps([row for args in ANCHORS for row in study(*args)],indent=2))
