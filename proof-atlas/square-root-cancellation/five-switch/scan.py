"""Run with sage -python scan.py. All band sums and comparisons use integers."""
import csv
from hashlib import sha256
from math import gcd, isqrt

import numpy as np
from sage.all import moebius, prime_range

START, PEAK, END = 68226537, 73791943, 77774198
STRIDE = (END-START+1500)//1500


def sieve(end):
    """Remove small prime factors once; squareful entries are zero."""
    mu = np.empty(end+1, dtype=np.int8)
    mu[0] = 0
    primes = list(map(int, prime_range(isqrt(end)+1)))
    for lo in range(1, end+1, 1000000):
        hi = min(lo+1000000, end+1)
        residual = np.arange(lo, hi, dtype=np.uint32)
        sign = np.ones(hi-lo, dtype=np.int8)
        for p in primes:
            if p*p >= hi:
                break
            multiples = slice((-lo) % p, None, p)
            residual[multiples] //= p
            sign[multiples] *= -1
            sign[(-lo) % (p*p)::p*p] = 0
        sign[residual > 1] *= -1
        mu[lo:hi] = sign
    for n in [*range(1,1000),*range(START, END, 9973),END]:
        assert int(mu[n]) == moebius(n)
    return mu


def band(prefix, x):
    return prefix[x] - prefix[x//2]


def run():
    mu = sieve(END)
    mu[::2] = 0
    mu[::3] = 0
    direct = np.cumsum(mu, dtype=np.int32)
    mu[::5] = 0
    stripped = np.cumsum(mu, dtype=np.int32)
    def parity(x):
        rows = mu[x//2+1:x+1]
        return [int(np.count_nonzero(rows == 1)), int(np.count_nonzero(rows == -1))]
    checkpoints = {str(x):[parity(x),parity(x//5)] for x in (START,PEAK,END)}
    counts = dict(offset=0,reinforce=0,zero=0)
    events = dict(large_up=0,large_down=0,small_up=0,small_down=0,flat=0)
    extrema = {}
    profile_hash = sha256()
    rows = []
    best_sq, best_x = 0, START
    for lo in range(START,END+1,STRIDE):
        hi = min(lo+STRIDE-1,END)
        x = np.arange(lo, hi+1, dtype=np.int64)
        a = band(stripped,x)
        b = band(stripped,x//5)
        v = band(direct,x)
        assert np.array_equal(a-b,v)
        product = a.astype(np.int64)*b
        counts['offset'] += int(np.count_nonzero(product > 0))
        counts['reinforce'] += int(np.count_nonzero(product < 0))
        counts['zero'] += int(np.count_nonzero(product == 0))
        for name,y in [('A',a),('B',b),('V',v),('triangle',abs(a)+abs(b))]:
            mn,mx = int(y.argmin()),int(y.argmax())
            val = extrema.setdefault(name,[int(y[mn]),lo+mn,int(y[mx]),lo+mx])
            if y[mn] < val[0]: val[:2] = [int(y[mn]),lo+mn]
            if y[mx] > val[2]: val[2:] = [int(y[mx]),lo+mx]
        xx = x[x>START]
        da = band(stripped,xx)-band(stripped,xx-1)
        db = band(stripped,xx//5)-band(stripped,(xx-1)//5)
        assert not np.any((da!=0)&(db!=0))
        assert np.max(abs(da))<=1 and np.max(abs(db))<=1
        for name,test in [('large_up',da==1),('large_down',da==-1),
                          ('small_up',db==1),('small_down',db==-1),('flat',(da==0)&(db==0))]:
            events[name] += int(np.count_nonzero(test))
        # Candidate by floating point, certified against every exact cross product.
        sq = v.astype(np.int64)**2
        i = int(np.argmax(sq/x))
        assert np.all(sq*x[i] <= sq[i]*x)
        if int(sq[i])*best_x > best_sq*int(x[i]): best_sq,best_x=int(sq[i]),int(x[i])
        i,j = int(v.argmin()),int(v.argmax())
        ref=[lo,hi,int(v[0]),int(v[-1]),int(v[i]),lo+i,int(v[j]),lo+j]
        profile_hash.update((','.join(map(str,ref))+'\n').encode())
        rows.append([lo,hi,int(a[0]),int(b[0]),int(v[0]),int(a.min()),int(a.max()),
                     int(b.min()),int(b.max()),int(v[i]),int(v[j])])
    assert sum(counts.values())==END-START+1 and sum(events.values())==END-START
    return dict(checkpoints=checkpoints,extrema=extrema,levels=counts,events=events,
                max_squared_ratio=[best_sq,best_x],profile_sha256=profile_hash.hexdigest()),rows


if __name__=='__main__':
    import json
    from pathlib import Path
    out = Path(__file__).resolve().parent
    summary, profile = run()
    (out/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
    with (out/'profile.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow('lo hi A B V minA maxA minB maxB minV maxV'.split())
        writer.writerows(profile)
