"""Run with sage -python quadratic.py. Ball arithmetic is used for the new divisor-pair test."""
from math import isqrt
from collections import Counter
from functools import lru_cache
import numpy as np
from sage.all import RealBallField, moebius
import json
X=6494029
T=X+isqrt(X)-1
B=isqrt(X)
R=RealBallField(100)
zeta2=R.pi()**2/6
# Enclose all harmonic numbers needed via absolute errors on integer reciprocals.
L=10**12
H=np.r_[np.int64(0),np.cumsum(L//np.arange(1,T+1,dtype=np.int64))]
def harm(n):
    return R(int(H[n]))/L + R(0).union(R(n))/L
@lru_cache(maxsize=None)
def kernel(n):
    start=1
    center=0
    width=0
    while start<=n:
        v=n//start
        end=n//v
        center+=v*(int(H[end])-int(H[start-1]))
        width+=v*(end-start+1)
        start=end+1
    return (R(center)+R(0).union(R(width)))/L
mu=np.array([int(moebius(d)) for d in range(1,B+1)],dtype=np.int64)
d=np.flatnonzero(mu)+1
sign=mu[d-1]
U=sum((R(int(m))/int(a) for a,m in zip(d,sign)),R(0))
V=sum((1/R(int(a))**2 for a in d),R(0))
def fmt(a):
    return str(a)
def evaluate(t):
    a1=sum((int(m)*harm(t//int(a)) for a,m in zip(d,sign)),R(0))
    diag=zeta2*t*V-sum((kernel(t//int(a)**2) for a in d),R(0))
    counts=Counter()
    # Each unordered off-diagonal pair is counted once and then doubled.
    signsums=[0,0]
    for i,a in enumerate(d):
        n=t//(a*d[:i])
        sides=sign[i]*sign[:i]
        for j,sgn in enumerate((1,-1)):
            q,mult=np.unique(n[sides==sgn],return_counts=True)
            for v,m in zip(q,mult):
                counts[int(v)]+=sgn*2*int(m)
            signsums[j]+=int((sides==sgn).sum())
    square=zeta2*t*U**2
    off=zeta2*t*(U**2-V)-sum((n*kernel(q) for q,n in counts.items() if n),R(0))
    signed=2*a1+diag+off-square
    from math import sqrt
    assert float(signed.lower())>512 and float(signed.upper())<597
    return dict(t=t,twice_short=fmt(2*a1), favorable_square=fmt(square), diagonal=fmt(diag),
                ordered_off_diagonal=fmt(off),off_minus_square=fmt(off-square),signed=fmt(signed),
                unsigned_pair_counts=signsums,short_over_sqrt=float(2*a1)/sqrt(t))
def primitive_bands(t):
    edges=(8,32,128,B)
    counts=[Counter() for edge in edges]
    # Store reciprocal sums exactly in Arb with a common row denominator a.
    reciprocals=[R(0) for edge in edges]
    for i,a in enumerate(d):
        bs=d[:i]
        height=a//np.gcd(a,bs)
        signs=sign[i]*sign[:i]
        previous=0
        for j,edge in enumerate(edges):
            mask=(height>previous)&(height<=edge)
            previous=edge
            if not mask.any():
                continue
            bb=bs[mask]
            ss=signs[mask]
            # Directed fixed-point interval for sum signs/b.
            per=sum(map(int,(ss*L)//bb))
            reciprocals[j]+=(R(per)+R(0).union(R(len(bb))))/(L*int(a))
            for sgn in (1,-1):
                qs,mult=np.unique(t//(a*bb[ss==sgn]),return_counts=True)
                for q,k in zip(qs,mult):
                    counts[j][int(q)]+=sgn*int(k)
    return {str(edge):str(2*(zeta2*t*reciprocals[j]-sum((v*kernel(q) for q,v in counts[j].items() if v),R(0)))) for j,edge in enumerate(edges)}
def main():
    results=[evaluate(t) for t in (X,6496573,T)]
    # At t=36 the squarefree support is 1,2,3,5,6. Only mu(6) changes.
    for last,constant in [(1,488294371),(-1,523825867)]:
        terms=list(zip([1,2,3,5,6],[1,-1,-1,-1,last]))
        off=-sum(2*x*y*kernel(36//(a*b)) for a,x in terms for b,y in terms if a<b)
        exact=R(constant)/6126120-zeta2*1286/25
        assert (off-zeta2*1286/25).overlaps(exact)
        assert exact.upper()<0 if last==1 else exact.lower()>0
    print(json.dumps(dict(cutoffs=results,primitive_bands_at_start=primitive_bands(X)),indent=2))
if __name__=='__main__':
    main()
