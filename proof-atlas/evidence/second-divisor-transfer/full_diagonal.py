"""Outward enclosures of the original positive diagonal, independent of the second transfer."""
import json
import numpy as np
from sage.all import RealBallField
from reduced_windows import WINDOWS,mobius

R=RealBallField(160)
Z=R.pi()**2/6
H=10**12
# Earlier signed-row upper bounds and A lower bounds on these full original-window segments.
# https://github.com/hypatiaa/arithmetic-fourier-rh/blob/72322ac579d3ab9c6f31f62cedad68e76585c635/proof-atlas/evidence/prime-pair-offsets/offset_windows.py
S_A_UPPER_LOWER={2548:(597,-39),496918:(-35043,-181),496919:(-35043,-194)}

def kernel_bounds(limit):
    sig_low=np.zeros(limit+1,dtype=np.int64)
    sig_high=np.zeros(limit+1,dtype=np.int64)
    # K(q)<2q. These prefix arrays and each individual divisor sum fit int64 here.
    assert (2*H+limit)*limit<2**63
    for d in range(1,limit+1):
        sig_low[d::d]+=H//d
        sig_high[d::d]+=(H+d-1)//d
    return np.cumsum(sig_low),np.cumsum(sig_high)

def weighted(v,counts):
    return sum(int(v[i])*int(counts[i]) for i in np.flatnonzero(counts))

def run(B,mu):
    cut=B//256
    a=np.flatnonzero(mu[1:B+1])+1
    small=a[a<=cut]
    tail=a[a>cut]
    T=(B+1)**2-1
    kl,ku=kernel_bounds(T//int(tail[0])**2)
    G=10**24
    lower=sum(G//int(i)**2 for i in tail)
    upper=lower+len(tail)
    inner_logs=sum((R(int(n)).log() for n in small),R(0))
    def enclosure(lo,hi):
        hiQ=np.bincount(hi//(tail*tail))
        loQ=np.bincount(lo//(tail*tail))
        low=R(len(small))/4+Z*lo*lower/G-R(weighted(ku,hiQ))/H
        high=len(small)*(3+R(hi).log())-2*inner_logs+Z*hi*upper/G-R(weighted(kl,loQ))/H
        return [int(low.lower().floor()),int(high.upper().ceil())]
    _,lo,hi=next(x for x in WINDOWS if x[0]==B)
    d=enclosure(lo,hi)
    s,a=S_A_UPPER_LOWER[B]
    return dict(B=B,window=[lo,hi],diagonal_integers=d,whole_shell_diagonal=enclosure(B*B,T),
                previous_signed_row_upper=s,previous_A_lower=a,independent_full_R_upper=s-2*a-d[0])

if __name__=='__main__':
    mu=mobius(max(x[0] for x in WINDOWS))
    print(json.dumps([run(x[0],mu) for x in WINDOWS],indent=2))
