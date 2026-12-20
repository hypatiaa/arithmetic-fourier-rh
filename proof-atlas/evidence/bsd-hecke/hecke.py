"""CM twists of y^2=x^3-x. Python 3, numpy, mpmath. Run with assertions enabled."""
from pathlib import Path
from math import isqrt,log,fsum,pi,sqrt
from fractions import Fraction as Q
import csv,json
import numpy as np
import mpmath as mp
if not __debug__: raise RuntimeError("Run without -O")
D=Path(__file__).resolve().parent
B=32768
X=2**20
def chi8(m):
    return (0,1,0,-1,0,-1,0,1)[m%8]
def chi17(m):
    return {0:0,1:1,16:-1}[pow(m,8,17)]
def legendre(n,p):
    v=pow(n,(p-1)//2,p)
    return -1 if v==p-1 else v
def direct(n,p):
    # Sum the histogram of y^2 at the p values of x^3 - n^2 x.
    x=np.arange(p,dtype=np.int64)
    h=np.bincount(x*x%p,minlength=p)
    return p-int(h[(x*x*x-n*n*x)%p].sum())
def primary(p):
    # Cornacchia with a square root of -1, followed by the primary sign.
    g=2
    while legendre(g,p)!=-1:g+=1
    a,b=p,pow(g,(p-1)//4,p)
    while b*b>p:a,b=b,a%b
    c=isqrt(p-b*b)
    assert c*c+b*b==p
    a,b=(b,c) if b%2 else (c,b)
    if (a+b)%4!=1:a=-a
    assert a%2 and b%2==0 and (a+b)%4==1
    return a,b
def sieve(n):
    s=bytearray([1])*n
    s[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\x00'*len(s[p*p::p])
    return [p for p,v in enumerate(s) if v]
def ideal_coefficients():
    # One primary generator for each odd norm ideal. Exclude the conductor at 17.
    z=[0]*B
    im=[0]*B
    H=isqrt(B)
    for a in range(-H,H+1):
        for b in range(-H,H+1):
            k=a*a+b*b
            if k>=B or b%2 or (a+b)%4!=1:continue
            z[k]+=chi17(k)*a
            im[k]+=chi17(k)*b
    assert not any(im)
    return z
def assemble(tr):
    c=[0]*B
    c[1]=1
    for p,u in tr.items():
        if p>=B:break
        for j in range(1,(B-1)//p+1):
            c[p*j]=u*c[j]-(p*c[j//p] if j%p==0 and p not in (2,17) else 0)
    return c
samples=json.loads((D/'comb.json').read_text())
for row in samples:
    s=row['inputs']['s']
    s=int(s)
    v=row['comb']
    assert v['offsets']==[-1,1] and Q(v['spread_x_t2s_over_N'])==Q(s,4)
    assert Q(v['carrier_half_turns_t1s'])==s and row['inputs']['N']==8
    assert abs(-v['walk_endpoint']['re']/sqrt(2)-chi8(s))<1e-11 and abs(v['walk_endpoint']['im'])<1e-11
assert {int(r['inputs']['s']) for r in samples}=={1,3,5,7}
T={17:{},34:{}}
rows=[]
primes=sieve(X)
for p in primes:
    a,b=primary(p) if p%4==1 and p!=17 else (0,0)
    for n in T:
        u=2*a*legendre(n,p) if a else 0
        T[n][p]=u
    v,w=T[17][p],T[34][p]
    assert w==v*chi8(p)
    if p<B:
        # Explicit cubic counts also at 2 and 17, where both factors are 1.
        assert v==direct(17,p) and w==direct(34,p)
        rows.append((p,p%8,a,b,chi8(p),v,w))
with (D/'primes.csv').open('w',newline='') as f:
    out=csv.writer(f)
    out.writerow(['p','mod8','primary_real_or_0','primary_imag_or_0','chi8','a17','a34'])
    out.writerows(rows)
r={'prime_bound_exclusive':B,'direct_primes_per_curve':len(rows),'coefficient_indices_per_curve':B-1,
   'split_sign_changes':sum(v!=w for *_,v,w in rows),'split_unchanged_nonzero':sum(v==w and v!=0 for *_,v,w in rows),
   'both_zero':sum(v==w==0 for *_,v,w in rows),'CM_trace_prime_count':len(primes),
   'numeric_note':'Assumed conductor and sign +1. Finite smoothed sums are diagnostics only.'}
norm17=sum(v*v for *_,v,w in rows)
norm34=sum(w*w for *_,v,w in rows)
raw=sum(v*w for *_,v,w in rows)
aligned=sum(v*w*sign for *_,sign,v,w in rows)
assert aligned==norm17==norm34 and norm17>0
r['prime_trace_vectors']={'squared_norm_each':norm17,'dot_product':raw,'twisted_dot_product':aligned,
    'cosine_exact':str(Q(raw,norm17)),'twisted_cosine_exact':str(Q(aligned,norm17))}
mp.mp.dps=65
C=ideal_coefficients()
windows=[]
for n,N in ((17,9248),(34,18496)):
    coeff=assemble(T[n])
    assert all(coeff[k]==C[k]*(chi8(k) if n==34 else 1) for k in range(1,B))
    # Check all local log-derivative powers separately, including inert squares.
    terms=[]
    for p,v in T[n].items():
        if p in (2,17):continue
        t,u=2,v
        k=p
        while k<X:
            if k<B:assert u==coeff[k]-(p*coeff[k//(p*p)] if k>=p*p else 0)
            terms.append((k,u*log(p)/k))
            t,u=u,v*u-p*t
            k*=p
    for x in [128,512,2048,8192,B,131072,524288,X]:
        L=log(x)
        W=-fsum((L-log(k))*v for k,v in terms if k<x)
        windows.append([n,x,2*W/L**2,2*(W-(log(2*pi/sqrt(N))+float(mp.euler))*L)/L**2])
    def central(M):
        rate=2*mp.pi/mp.sqrt(N)
        return 2*mp.fsum(mp.mpf(coeff[k])*mp.exp(-rate*k)/k for k in range(1,M+1))
    r[str(n)]={'N':N,'central_at_1024':mp.nstr(central(1024),19),'central_at_2048':mp.nstr(central(2048),19)}
with (D/'windows.csv').open('w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['n','X_exclusive','raw','linear_term_removed'])
    w.writerows(windows)
# The two x-squareclass triples below are independent modulo torsion and doubles.
# Encode a nonzero rational squareclass by sign and parity at 2 and 17.
def bits(x):
    assert x
    a=int(x<0)
    x=abs(x)
    for bit,p in [(2,2),(4,17)]:
        while x%p==0:x//=p;a^=bit
    assert isqrt(x)**2==x
    return a
def triple(x):
    u=[x,x-34,x+34]
    return sum(bits(q if q else u[(j+1)%3]*u[(j+2)%3])<<(3*j) for j,q in enumerate(u))
for x,y in [(-2,48),(-16,120)]:assert y*y==x**3-34**2*x
span={0}
for x in [0,34,-2,-16]:
    span|={a^triple(x) for a in span}
assert len(span)==16 and triple(-34)==triple(0)^triple(34)
r['distinct_descent_images']=len(span)
(D/'hecke.json').write_text(json.dumps(r,indent=2)+'\n')
print(r,windows)
