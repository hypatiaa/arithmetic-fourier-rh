"""Run with sage -python matching.py. All reported inequalities use integers."""
import math
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from sage.all import QQ, moebius, prime_range

SCALE = 10**7
K = 256  # even. The tail lies between w(K) and w(K+1).


def mobius_segment(a, b):
    # Only positive integers occur in the large windows.
    values = np.arange(a, b+1, dtype=np.int64)
    unfactored = values.copy()
    signs = np.ones(len(values), dtype=np.int8)
    for prime in prime_range(math.isqrt(b)+1):
        p = int(prime)
        start = (-a) % p
        if start >= len(values):
            continue
        signs[start::p] *= -1
        unfactored[start::p] //= p
        signs[(-a) % (p*p)::p*p] = 0
    signs[unfactored > 1] *= -1
    return values, signs


def prefix_window(seed, k, cutoffs):
    a, b = int(cutoffs[0]//k), int(cutoffs[-1]//k)
    ns, mu = mobius_segment(a+1, b) if b>a else (np.array([], dtype='int64'),)*2
    odd = ns % 2 == 1
    offsets = cutoffs//k - a
    def accumulate(base, hits):
        return np.r_[base, base + np.cumsum(hits, dtype=np.int64)][offsets]
    count, signed, coprime_neg = seed
    neg = accumulate((count-signed)//2, odd & (mu == -1))
    pos = accumulate((count+signed)//2, odd & (mu == 1))
    neg6 = accumulate(coprime_neg, odd & (ns % 3 != 0) & (mu == -1))
    return pos, neg, neg6


def weight_table(last):
    harmonics = [QQ(0)]
    for k in range(1,last+1):
        harmonics.append(harmonics[-1]+QQ(1)/k)
    return [h-harmonics[k//2] for k,h in enumerate(harmonics)]


def run_window(x, counts):
    length = math.isqrt(x)
    cutoffs = np.arange(x,x+length,dtype=np.int64)
    seed_args = ''.join(f'{x//k}\n' for k in range(1,K+1))
    rows = subprocess.check_output([counts],input=seed_args,text=True).splitlines()
    seeds = [None]+[tuple(map(int,r.split())) for r in rows]
    w = weight_table(K+1)
    pos1, neg1, _ = prefix_window(seeds[1],1,cutoffs)
    pos2, prev, prev6 = prefix_window(seeds[2],2,cutoffs)
    outer = pos1-pos2
    control = outer + neg1-prev
    cap_lo = np.zeros(length,dtype=np.int64)
    cap_hi = cap_lo.copy()
    thirds60 = cap_lo.copy()
    for k in range(2,K):
        _, nxt, nxt6 = prefix_window(seeds[k+1],k+1,cutoffs)
        band = prev-nxt
        cap_lo += int((w[k]*SCALE).floor()) * band
        cap_hi += int((w[k]*SCALE).ceil()) * band
        if 3 <= k <= 5:
            thirds60 += int(60*w[k]) * (prev6-nxt6)
        prev, prev6 = nxt, nxt6
    cap_lo += int((w[K]*SCALE).floor())*prev
    cap_hi += int((w[K+1]*SCALE).ceil())*prev
    lo, hi = outer*SCALE-cap_hi, outer*SCALE-cap_lo
    assert np.all(0 < thirds60) and np.all(thirds60 <= (cap_lo//SCALE)*60)
    assert np.all(lo > 0) and np.all(control >= outer)
    return dict(x=x,length=length,outer_start=int(outer[0]),
                thirds60_start=int(thirds60[0]),thirds60_min=int(min(thirds60)),
                thirds60_max=int(max(thirds60)),cap_lo_start=int(cap_lo[0])//SCALE,
                cap_hi_start=-(-int(cap_hi[0])//SCALE),min_deficit=int(min(lo))//SCALE,
                max_deficit=-(-int(max(hi))//SCALE),control_min=int(min(control)),
                control_max=int(max(control)),
                window_deficit_lower=sum(map(int,lo))//SCALE)


def exact_small():
    w = weight_table(200)
    for t in range(1,201):
        sources = [r for r in range(1,t+1,2) if 2*r>t and moebius(r)==1]
        capacities = {q:w[t//q] for q in range(1,t//2+1,2) if moebius(q)==-1}
        credit = sum(capacities.values(),QQ(0))
        # Each recipient is depleted before the next is opened.
        recipients = iter(capacities)
        q = next(recipients,None)
        unmatched = QQ(0)
        for r in sources:
            left = QQ(1)
            while left and q is not None:
                used = min(left,capacities[q])
                capacities[q] -= used
                left -= used
                if not capacities[q]:
                    q = next(recipients,None)
            unmatched += left
        assert unmatched == max(0,len(sources)-credit)
        eligible = [r//3 for r in sources if r%3==0]
        assert len(set(eligible))==len(eligible)
        assert all(q in capacities and w[t//q] <= 1 for q in eligible)
        direct = sum((w[t//q] for q in eligible),QQ(0))
        bins = sum((w[k] for k in (3,4,5) for q in range(t//(k+1)+1,t//k+1)
                    if math.gcd(q,6)==1 and moebius(q)==-1),QQ(0))
        assert bins == direct


def check_window_counter(counts):
    x = 1500
    data = run_window(x,counts)
    w = weight_table(x+math.isqrt(x))
    deficits, transfers, controls = [], [], []
    for t in range(x,x+math.isqrt(x)):
        roots = [(r,int(moebius(r))) for r in range(1,t+1,2)]
        sources = [r for r,sign in roots if 2*r>t and sign==1]
        credit = sum((w[t//r] for r,sign in roots if 2*r<=t and sign==-1),QQ(0))
        transfers.append(60*sum((w[t//(r//3)] for r in sources if r%3==0),QQ(0)))
        deficits.append(len(sources)-credit)
        controls.append(sum(1 for r,sign in roots if 2*r>t and sign))
        if t==x:
            assert len(sources)==data['outer_start']
            assert data['cap_lo_start']<=credit<=data['cap_hi_start']
    assert data['min_deficit']<=min(deficits)<=max(deficits)<=data['max_deficit']
    assert data['window_deficit_lower']<=sum(deficits)
    assert (min(transfers),max(transfers))==(data['thirds60_min'],data['thirds60_max'])
    assert (min(controls),max(controls))==(data['control_min'],data['control_max'])


if __name__ == '__main__':
    exact_small()
    print('Exact small matching checks passed at t=1..200')
    with tempfile.TemporaryDirectory() as temp:
        counts = Path(temp)/'counts'
        subprocess.run(['g++','-O3','-std=c++17',Path(__file__).with_name('odd_counts.cpp'),
                        '-o',counts],check=True)
        check_window_counter(counts)
        for start in (6494029,246928484461):
            print(run_window(start,counts))
