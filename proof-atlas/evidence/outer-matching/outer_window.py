"""Rebuild both residual ledgers using Sage 10.9, NumPy and odd_counts.cpp."""
from pathlib import Path
import math
import subprocess
import tempfile
import numpy as np
from sage.all import moebius, prime_pi
from matching import K, SCALE, prefix_window, mobius_segment, weight_table

WHEEL = 2*3*5*7*37
wheel = np.r_[0, np.cumsum([math.gcd(i,WHEEL)==1 for i in range(1,WHEEL+1)])]


def eligible_seed(n):
    # Inclusion-exclusion over squares, with exact counts in the coprime wheel.
    if n < 2:
        return 0
    d, mu = mobius_segment(1,math.isqrt(n))
    use = (np.gcd(d,WHEEL)==1) & (mu!=0)
    limits = n//(d[use]**2)
    return int(np.sum(mu[use]*(limits//WHEEL*wheel[-1]+wheel[limits%WHEEL])))-1


def eligible_prefix(ns):
    a,b = int(ns[0]),int(ns[-1])
    d,mu = mobius_segment(a+1,b)
    increases = (mu!=0) & (np.gcd(d,WHEEL)==1) & (d>1)
    return eligible_seed(a)+np.r_[0,np.cumsum(increases)][ns-a]


def run(x, binary):
    ts=np.arange(x,x+math.isqrt(x),dtype=np.int64)
    seeds=[x//k for k in range(1,K+1)]+[5*x//6]
    output=subprocess.check_output([binary],input=''.join(f'{n}\n' for n in seeds),text=True)
    rows=[tuple(map(int,row.split())) for row in output.splitlines()]
    pref=lambda k: prefix_window(rows[k-1],k,ts)[:2]
    full=pref(1)
    prev=pref(2)
    outer=[f-i for f,i in zip(full,prev)]
    prefix=prefix_window(rows[-1],6,5*ts)[:2]
    early=[f-i for f,i in zip(prefix,prev)]
    w=weight_table(K+1)
    lo=[np.zeros_like(ts),np.zeros_like(ts)]
    hi=[a.copy() for a in lo]
    for k in range(2,K):
        nxt=pref(k+1)
        for i in range(2):
            band=prev[i]-nxt[i]
            lo[i]+=int((w[k]*SCALE).floor())*band
            hi[i]+=int((w[k]*SCALE).ceil())*band
        prev=nxt
    for i in range(2):
        lo[i]+=int((w[K]*SCALE).floor())*prev[i]
        hi[i]+=int((w[K+1]*SCALE).ceil())*prev[i]
        assert np.all(early[1-i]*SCALE>=hi[i])
    pairs=eligible_prefix(ts//37)-eligible_prefix(ts//42)
    assert np.all(pairs>0)
    low=(outer[0]-pairs)*SCALE-hi[1]
    high=(outer[0]-pairs)*SCALE-lo[1]
    assert np.all(low>0)
    # Safe for int64: subtract opposite-sign masses before scaling.
    s1lower=(outer[0]-outer[1])*SCALE+(lo[0]-hi[1])
    isolated=int(prime_pi(x)-prime_pi(5*int(ts[-1])//6))
    return dict(start=x,cutoffs=len(ts),pairs_start=int(pairs[0]),pairs_min=int(pairs.min()),
                pairs_max=int(pairs.max()),unpaid_min=int(low.min())//SCALE,
                unpaid_max=-(-int(high.max())//SCALE),isolated_negative_min=isolated,
                any_shared_factor_unpaid_min=isolated+int(s1lower.min())//SCALE)


def check():
    for t in range(1,1600):
        expected={d for d in range(t//42+1,t//37+1) if d>1 and math.gcd(d,WHEEL)==1
                  and moebius(d)!=0}
        assert len(expected)==eligible_seed(t//37)-eligible_seed(t//42)
        used=set()
        for d in expected:
            a,b=35*d,37*d
            assert 5*t<6*a<6*b<=6*t and moebius(a)*moebius(b)==-1
            assert a not in used and b not in used
            used.update((a,b))
    print("Direct edge and wheel checks passed through 1599")


if __name__=="__main__":
    check()
    with tempfile.TemporaryDirectory() as temp:
        binary=Path(temp)/'counts'
        subprocess.run(['g++','-O3','-std=c++17',Path(__file__).with_name('odd_counts.cpp'),
                        '-o',binary],check=True)
        for x in (6494029,246928484461):
            print(run(x,binary))
