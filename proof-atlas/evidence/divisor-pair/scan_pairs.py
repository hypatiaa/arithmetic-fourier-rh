"""Certify a one-sided divisor-pair inequality through the end of the small window."""
import json
from math import isqrt
import numpy as np

SCALE=10**9
TOP=6496576

def scan():
    # Integral tail >= 1/(m+1) proves this rational lower bound for zeta(2).
    base=10**14
    m=20000
    lower=sum(base//(k*k) for k in range(1,m+1))+base//(m+1)
    assert lower*10**6 > 1644934*base
    n=np.arange(1,TOP+1,dtype=np.int64)
    prime=np.ones(TOP+1,dtype=bool)
    prime[:2]=False
    for p in range(2,isqrt(TOP)+1):
        if prime[p]:
            prime[p*p::p]=False
    mu=np.ones(TOP+1,dtype=np.int8)
    num=np.ones(TOP+1,dtype=np.int64)
    for p in map(int,np.flatnonzero(prime)):
        mu[p::p]*=-1
        num[p::p]*=1-p
        if p*p<=TOP:
            mu[p*p::p*p]=0
    signed_hi=np.r_[0,np.cumsum(-((-num[1:]*SCALE)//n))]
    sigma_hi=np.zeros(TOP+1,dtype=np.int64)
    for k in range(1,TOP+1):
        sigma_hi[k::k]+=(SCALE+k-1)//k
    h_lo=np.r_[0,np.cumsum(SCALE//n)]
    short_step=np.zeros_like(sigma_hi)
    kernel_step=np.zeros_like(sigma_hi)
    norm_step=np.zeros_like(sigma_hi)
    for a in range(1,isqrt(TOP)+1):
        sign=int(mu[a])
        if not sign:
            continue
        aa=a*a
        # On entry t=a^2, the new harmonic summand is mu(a)*H_a.
        short_step[aa]+=sign*(h_lo[a] if sign==1 else h_lo[a]+a)
        short_step[aa+a::a]+=(sign*SCALE)//np.arange(a+1,TOP//a+1)
        norm_step[aa]=(1644934*SCALE)//(10**6*aa)
        kernel_step[aa::aa]+=sigma_hi[1:TOP//aa+1]
    # All arrays represent sums in fixed-point units. At TOP, even
    # the uncancelled kernels total < 4*TOP*SCALE + O(TOP*log(TOP)^2).
    diag_lo=np.r_[0,n]*norm_step.cumsum()-kernel_step.cumsum()
    upper=(signed_hi-2*short_step.cumsum()-diag_lo)[1:]
    assert np.all(upper<0)
    out=dict(cutoffs=[1,TOP],scale=SCALE,positive_or_zero_upper_bounds=int((upper>=0).sum()),
             largest_certified_upper=int(upper.max())/SCALE,cutoff_of_largest_upper=int(upper.argmax())+1)
    w=upper[6494029-1:]
    out["window_upper_range_fixed_point"]=[int(w.min()),int(w.max())]
    return out
if __name__=='__main__':
    print(json.dumps(scan(),indent=2))
