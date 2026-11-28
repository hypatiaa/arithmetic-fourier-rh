"""Whole-window Sage certificates for the 35r and 210r rows. Run with sage -python."""
import json
from math import isqrt
from pathlib import Path
import sys

import numpy as np

parent = Path(__file__).resolve().parent.parent
for sibling in ('prime-pair-offsets', 'PRIME_PAIR_OFFSETS_20261128'):
    if (parent / sibling / 'offset_windows.py').is_file():
        sys.path.insert(0, str(parent / sibling))
        break
from offset_windows import L, R, Z, WINDOWS, rows, sieve


def interval(lower, upper):
    return [sum(lower), sum(upper)]


def direct_example(p, t, primes, credits, positive):
    def weight(n):
        den = p*int(n)
        k = t//den
        return Z*t/den - R([0, 12, 30, 46, 67][k])/12

    old = sum((weight(q) for q in primes if q != p), R(0))
    old -= sum((weight(n) for n in credits[2]), R(0))
    old -= sum((weight(n) for n in credits[3]), R(0))
    assert old.lower() > 0
    new = sum((weight(n) for k in positive for n in positive[k]), R(0))
    rest = old + new
    report = {'prime': p, 'extra_demand': str(new)}
    for n in credits[5]:
        w = weight(n)
        if 'first_endpoint' not in report and old.upper() < w.lower():
            assert old.lower() > 0
            report.update(first_endpoint=int(n), first_endpoint_credit_remaining=str(w-old))
        if rest.upper() < w.lower():
            assert rest.lower() > 0
            report.update(last_endpoint=int(n), last_endpoint_payment_after_entering=str(rest),
                          last_endpoint_unused=str(w-rest))
            return report
        if 'first_endpoint' not in report:
            assert old.lower() > w.upper()
            old -= w
        assert rest.lower() > w.upper()
        rest -= w
    raise AssertionError('all remaining 5r credits exhausted')


def analyze(a,b):
    B=isqrt(a)
    assert isqrt(b)==B
    sp, mu, _ = sieve(B)
    n = np.arange(1,B+1,dtype=np.int64)
    n = n[2*n>B]
    primes = n[sp[n]==n]
    cols = {}
    for s in (2,3,5,35,210):
        part=n[n%s==0]
        r=part//s
        keep=(r>=2)&(sp[r]==r)&(np.gcd(s,r)==1)
        if s in (2,3,5):
            keep &= (sp[part]==s)
        cols[s]=part[keep]
        assert np.all(mu[cols[s]] == (1 if s<=5 else -1))
    assert sum(map(len,cols.values()))==len(set(int(x) for arr in cols.values() for x in arr))
    used_lo,used_hi=rows(primes,primes,1,a,b,True)
    lower=[-v for v in used_hi]
    upper=[-v for v in used_lo]
    budget={}
    for s in (2,3,5,35,210):
        low,high=rows(primes,cols[s],1,a,b)
        if s<=5:
            lower=[x+y for x,y in zip(lower,low)]
            upper=[x+y for x,y in zip(upper,high)]
        else:
            lower=[x-y for x,y in zip(lower,high)]
            upper=[x-y for x,y in zip(upper,low)]
        budget[s]=dict(columns=len(cols[s]),weight=interval(low,high),
                       cumulative_margin=interval(lower,upper),minimum_row_margin=min(lower),
                       maximum_row_margin=max(upper))
    assert budget[3]['maximum_row_margin']<0
    assert all(budget[s]['minimum_row_margin']>0 for s in (5,35,210))
    return dict(cutoffs=[a,b],B=B,prime_rows=len(primes),common_multiplier=1,
                micro_units_per_weight=L,prime_demand=interval(used_lo,used_hi),stages=budget,
                example=direct_example(int(primes[0]),a,primes,
                    {s:cols[s] for s in (2,3,5)},{s:cols[s] for s in (35,210)}))


def certificate():
    result=[]
    for start,_,_ in WINDOWS:
        end=start+isqrt(start)-1
        a=start
        while a<=end:
            b=min(end,(isqrt(a)+1)**2-1)
            result.append(analyze(a,b))
            a=b+1
    return result


if __name__=='__main__':
    print(json.dumps(certificate(),indent=2))
