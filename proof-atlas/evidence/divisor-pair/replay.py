"""Replay with Python + NumPy, or sage -python. All certificates use integer arithmetic."""
from math import isqrt
from fractions import Fraction
import json
import numpy as np

X = 6494029
T = X + isqrt(X) - 1
SCALE = 10**12
B = isqrt(T)
assert B == isqrt(X)
def bounds(lo, hi):
    return [int(lo.min()) / SCALE, int(hi.max()) / SCALE]

def sieve():
    prime = np.ones(T+1, dtype=bool)
    prime[:2] = False
    for p in range(2,isqrt(T)+1):
        if prime[p]:
            prime[p*p::p] = False
    mu = np.ones(T+1, dtype=np.int8)
    mu[0] = 0
    num = np.ones(T+1, dtype=np.int64)
    # For p>sqrt(T) the slices are short. Materialize all prime indices once.
    primes = np.flatnonzero(prime)
    for p in map(int, primes):
        mu[p::p] *= -1
        num[p::p] *= 1-p
        if p*p <= T:
            mu[p*p::p*p] = 0
    return primes, mu, num

def run():
    primes, mu, num = sieve()
    M = mu.cumsum(dtype=np.int32)
    ts = np.arange(X,T+1,dtype=np.int64)
    s_lo = s_hi = 0
    small = {}
    queries = set(X//int(p) for p in primes if B<p<=2*B)
    for start in range(1,X+1,100000):
        n = np.arange(start,min(start+100000,X+1),dtype=np.int64)
        # max |num| <= T and T*SCALE < 2^63. Each batch sums <= 10^17.
        v = num[n]*SCALE
        floor = v//n
        ceil = -((-v)//n)
        for q in sorted(q for q in queries if start<=q<=n[-1]):
            small[q]=(s_lo+int(floor[:q-start+1].sum()), s_hi+int(ceil[:q-start+1].sum()))
        s_lo += int(floor.sum())
        s_hi += int(ceil.sum())
    ns = ts[1:]
    v = num[ns]*SCALE
    lo = s_lo + np.r_[0, np.cumsum(v//ns)]
    hi = s_hi + np.r_[0, np.cumsum(-((-v)//ns))]
    # Strict rational bounds, compared against constant sqrt(X) by squaring.
    assert int(lo.min())>0 and (1000*int(hi.max()))**2 < 235**2*X*SCALE**2
    bands = [(1,1),(2,2),(3,4),(5,8),(9,32),(33,128),(129,B)]
    h_lo = np.zeros(len(ts),dtype=np.int64)
    h_hi = h_lo.copy()
    parts=[]
    for a,b in bands:
        l = np.zeros_like(h_lo)
        u = l.copy()
        for k in range(a,b+1):
            v = SCALE*M[ts//k].astype(np.int64)
            l += v//k
            u -= (-v)//k
        parts.append([a,b,bounds(l[:1],u[:1]),bounds(l,u)])
        h_lo += l
        h_hi += u
    assert list(mu[:11]) == [0,1,-1,-1,0,-1,1,-1,0,0,1]
    for n in [15,25,49,105,2310,30030,X,T]:
        ds = [d for d in range(1,isqrt(n)+1) if n%d==0]
        divs = set(ds)|{n//d for d in ds}
        assert sum(int(mu[d]) for d in divs)==0
        assert sum(d*int(mu[d]) for d in divs)==int(num[n])
    assert np.all((lo-h_hi)*B >= -ts*SCALE) and np.all((hi-h_lo)*B <= ts*SCALE)
    outer = M[ts].astype(np.int64)*SCALE
    # At each cutoff the doubled inner component is S_1(t)-M(t).
    pset = primes[(primes>B) & (primes<=2*B)]
    shifts=[(s_lo+int(p)*small[X//int(p)][0], s_hi+int(p)*small[X//int(p)][1]) for p in pset]
    updates = num[ns]*SCALE
    def change(mask):
        return [int((updates[mask]//ns[mask]).sum())/SCALE,int((-((-updates[mask])//ns[mask])).sum())/SCALE]
    # Independent check of the viewer lift via full unit orbits grouped by denominator.
    from math import gcd, cos, sin, tau
    t0=48
    for h in [1,2,11,37,46,49]:
        direct=sum(sum(Fraction(1,k) for k in range(1,t0//q+1))*
                   sum(complex(cos(tau*h*a/q),sin(tau*h*a/q)) for a in range(1,q+1) if gcd(a,q)==1)
                   for q in range(1,t0+1))
        rhs=sum(d*sum(Fraction(int(num[n]),n) for n in range(1,t0//d+1))
                for d in range(1,t0+1) if h%d==0)
        assert abs(direct-float(rhs))<1e-9
    out=dict(cutoffs=[X,T],scale=SCALE,seed=bounds(lo[:1],hi[:1]),range=bounds(lo,hi),
             at_end=bounds(lo[-1:],hi[-1:]),outer_at_seed=int(M[X]),outer_range=[int(M[ts].min()),int(M[ts].max())],
             inner_at_seed=bounds(lo[:1]-outer[:1],hi[:1]-outer[:1]),inner_range=bounds(lo-outer,hi-outer),
             hyperbola_bands=parts,head=bounds(h_lo,h_hi),tail=bounds(lo-h_hi,hi-h_lo),
             tail_at_seed=bounds(lo[:1]-h_hi[:1],hi[:1]-h_lo[:1]), largest_cutoff=int(ts[hi.argmax()]),
             smallest_cutoff=int(ts[lo.argmin()]),num_primes_in_updates=int(np.isin(ns,primes).sum()),
             prime_drift=change(np.isin(ns,primes)),composite_drift=change(~np.isin(ns,primes)),
             shift_family=dict(count=len(shifts),range=[min(l for l,u in shifts)/SCALE,max(u for l,u in shifts)/SCALE]),
             upper_bound="235/1000 times sqrt(t), every cutoff in this window")
    return out
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
