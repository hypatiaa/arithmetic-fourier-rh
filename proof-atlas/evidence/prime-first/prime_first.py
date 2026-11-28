"""sage -python prime_first.py [directory containing matching.py and odd_counts.cpp]"""
import math
import subprocess
import sys
import tempfile
from functools import cache
from pathlib import Path

import numpy as np
from sage.all import QQ, RealBallField, ZZ, moebius, prime_pi, prime_range

HERE=Path(__file__).resolve().parent
BASE=Path(sys.argv[1]) if len(sys.argv)>1 else HERE.parent/'outer-matching'
sys.path.insert(0,str(BASE))
from matching import K, SCALE, prefix_window, mobius_segment, weight_table


def rows(binary, args):
    output=subprocess.check_output([binary],input=''.join(f'{v}\n' for v in args),text=True)
    return (tuple(map(int,line.split())) for line in output.splitlines())


def shell_groups(ts, binary):
    starts=[int(ts[0]),int(ts[0]//2)]
    query=set()
    for u in starts:
        a=u
        while a:
            b=a
            while b:
                query.add(b)
                b//=3
            a//=5
    query=sorted(query)
    seeds=dict(zip(query,rows(binary,query)))
    @cache
    def prefix_seed(n,m):
        if not n:
            return 0,0
        if m==2:
            return seeds[n][:2]
        p=5 if m==30 else 3
        u,v=prefix_seed(n,m//p)
        q,s=prefix_seed(n//p,m)
        return u-q,v+s
    def prefix(ns,m):
        a,b=int(ns[0]),int(ns[-1])
        u,s=prefix_seed(a,m)
        v,mu=mobius_segment(a+1,b)
        good=np.gcd(v,m)==1
        return [base+np.r_[0,np.cumsum(good & (mu==sign))][ns-a]
                for sign,base in [(1,(u+s)//2),(-1,(u-s)//2)]]
    shells={}
    for m in (2,6,30):
        shells[m]=[x-y for x,y in zip(prefix(ts,m),prefix(ts//2,m))]
    blocks=[[a-b for a,b in zip(shells[m],shells[n])] for m,n in [(2,6),(6,30)]]
    return shells[2],sum(np.minimum(*block) for block in blocks)


def inner_credit(ts,binary):
    query=[int(ts[0])//k for k in range(1,K+1)]
    seeds=list(rows(binary,query))
    w=weight_table(K+1)
    prev=prefix_window(seeds[1],2,ts)[:2]
    lo=[np.zeros_like(ts),np.zeros_like(ts)]
    hi=[a.copy() for a in lo]
    for k in range(2,K):
        nxt=prefix_window(seeds[k],k+1,ts)[:2]
        for i in (0,1):
            band=prev[i]-nxt[i]
            lo[i]+=int((w[k]*SCALE).floor())*band
            hi[i]+=int((w[k]*SCALE).ceil())*band
        prev=nxt
    for i in (0,1):
        lo[i]+=int((w[K]*SCALE).floor())*prev[i]
        hi[i]+=int((w[K+1]*SCALE).ceil())*prev[i]
    return lo,hi


def prime_prefix(ns):
    a,b=int(ns[0]),int(ns[-1])
    v=np.arange(a+1,b+1,dtype=np.int64)
    prime=np.ones(len(v),dtype=bool)
    for p in map(int,prime_range(math.isqrt(b)+1)):
        start=max(p*p,((a+p)//p)*p)
        if start<=b:
            prime[start-a-1::p]=False
    # All cutoffs used here have a > 2.
    return int(prime_pi(a))+np.r_[0,np.cumsum(prime)][ns-a]


def signed_seed(x,binary):
    # S = sum_{k<=B} M(x/k)/k + sum_{n<=x/(B+1)} mu(n)*(H_(x/n)-H_B).
    B=math.isqrt(x)
    qs=[x//k for k in range(1,B+1)]
    query=sorted(set(qs)|{n//2 for n in qs})
    odd=dict(zip(query,(r[1] for r in rows(binary,query))))
    R=RealBallField(100)
    total=R(0)
    for k,n in enumerate(qs,1):
        total+=R(odd[n]-odd[n//2])/k
    _,sign=mobius_segment(1,x//(B+1))
    psiB=R(B+1).psi()
    for n,mu in enumerate(sign,1):
        if mu:
            total+=int(mu)*(R(x//n+1).psi()-psiB)
    return total


def signed_window(ts,binary):
    x,y=int(ts[0]),int(ts[-1])
    den=10**9
    seed=signed_seed(x,binary)*den
    low=int(seed.lower().floor()); high=int(seed.upper().ceil())
    v=np.arange(x+1,y+1,dtype=np.int64)
    rest=v.copy(); num=np.ones_like(v)
    for p in map(int,prime_range(math.isqrt(y)+1)):
        start=(-x-1)%p
        if start>=len(v):
            continue
        num[start::p]*=(1-p)
        pk=p
        while pk<=y:
            i=(-x-1)%pk
            rest[i::pk]//=p
            pk*=p
    seen=rest>1
    num[seen]*=1-rest[seen]
    # Python integers keep scaled products exact at the larger cutoff.
    delta=[divmod(int(b)*den,int(n)) for b,n in zip(num,v)]
    dlo=np.array([a for a,_ in delta],dtype='int64')
    dhi=dlo+np.array([r!=0 for _,r in delta])
    return low+np.r_[0,dlo.cumsum()],high+np.r_[0,dhi.cumsum()],den


def run(x,binary):
    ts=np.arange(x,x+math.isqrt(x),dtype=np.int64)
    outer,k=shell_groups(ts,binary)
    lo,hi=inner_credit(ts,binary)
    primes=prime_prefix(ts)-prime_prefix(ts//2)
    assert np.all(lo[0]>=primes*SCALE)
    slack=[lo[1-i]-(outer[i]-k)*SCALE for i in (0,1)]
    assert all(np.all(a>=0) for a in slack)
    assert all(np.all(outer[i]*SCALE>hi[1-i]) for i in (0,1))
    s,t,den=signed_window(ts,binary)
    remaining_lo=np.maximum(s,0); remaining_hi=np.maximum(t,0)
    # For positive S the negative residual sets the number of paired units used.
    pos_def_lo=outer[0]*SCALE-hi[1]; pos_def_hi=outer[0]*SCALE-lo[1]
    neg_def_lo=outer[1]*SCALE-hi[0]; neg_def_hi=outer[1]*SCALE-lo[0]
    used_lo=np.minimum(pos_def_lo,neg_def_lo); used_hi=np.minimum(pos_def_hi,neg_def_hi)
    return dict(start=x,length=len(ts),prime_range=[int(primes.min()),int(primes.max())],
                prime_start=int(primes[0]),reserve_range=[int(k.min()),int(k.max())],
                minimum_slack=[int(v.min())//SCALE for v in slack],
                matched_outer_enclosure=[int(used_lo.min())//SCALE,-(-int(used_hi.max())//SCALE)],
                signed_range=[int(s.min())/den,int(t.max())/den],
                unpaid_positive=[int(remaining_lo.min())/den,int(remaining_hi.max())/den],
                seed_interval=[int(s[0])/den,int(t[0])/den])


def exact_test():
    for t in range(1,201):
        from sage.all import is_prime
        w=weight_table(t)
        roots=[n for n in range(1,t+1,2) if moebius(n)]
        outer=[[n for n in roots if 2*n>t and moebius(n)==s] for s in (1,-1)]
        credit=[sum((w[t//n] for n in roots if 2*n<=t and moebius(n)==s),QQ(0)) for s in (1,-1)]
        pairs=[]
        for p in (3,5):
            block=[[n for n in side if n%p==0 and (p==3 or n%3!=0)] for side in outer]
            pairs.extend(zip(*block))
        lists=[[e[i] for e in pairs] for i in (0,1)]
        residual=[]
        for i,side in enumerate(outer):
            paired=lists[i]
            assert all(not is_prime(n) for n in paired)
            first=sorted(set(side)-set(paired),key=lambda n:(not is_prime(n),n))
            balance=credit[1-i]; rem={}
            for n in first+paired:
                pay=min(1,balance); balance-=pay; rem[n]=1-pay
            if i==1:
                assert sum(rem[n] for n in side if is_prime(n))==max(0,sum(is_prime(n) for n in side)-credit[0])
            residual.append(rem)
        for a,b in pairs:
            assert math.gcd(a,b)>1
            charge=min(residual[0][a],residual[1][b])
            residual[0][a]-=charge; residual[1][b]-=charge
        d,e=[max(0,len(outer[i])-credit[1-i]) for i in (0,1)]
        assert sum(residual[0].values())==d-min(len(pairs),d,e)
    print("Explicit rational endpoint ledger verified for every t from 1 through 200",flush=True)


if __name__=='__main__':
    exact_test()
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'counts'
        subprocess.run(['g++','-O3','-std=c++17',BASE/'odd_counts.cpp','-o',binary],check=True)
        for x in (6494029,246928484461):
            print(run(x,binary),flush=True)
