"""Exact Fourier checks. Standard Python 3. Run with assertions enabled."""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd,isqrt,prod
from itertools import product,accumulate
from collections import Counter
import json,csv
if not __debug__:raise RuntimeError('Assertions are required')
D=Path(__file__).resolve().parent
def table(name,keys,rows):
    with (D/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(keys);w.writerows(rows)
def save(name,obj):
    (D/name).write_bytes((json.dumps(obj,indent=2,sort_keys=True)+'\n').encode())
B=65535
f=bytearray([1])*(B+1);f[:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
    if f[p]:f[p*p::p]=bytes(len(f[p*p::p]))
assert sum(f)==6542
# Direct Farey enumeration versus an independent divisor recursion for mu.
N=256
M=[0,1]+[0]*(N-1)
for d in range(1,N+1):
    for n in range(2*d,N+1,d):M[n]-=M[d]
M=list(accumulate(M))
pen=json.loads((D/'pen.json').read_text())
assert [row['inputs']['q'] for row in pen]==[p for p in range(3,98) if f[p]]
farey=[]; searches=[]; examples=[]; forms={}
for row in pen:
    p=row['inputs']['q']
    chi=[0]+[1 if pow(a,(p-1)//2,p)==1 else -1 for a in range(1,p)]
    if not row['residue_class_sums_truncated']:assert chi==row['residue_class_sums']
    assert row['exact_cyclotomic_laws']['E7_quadratic_square_equals_chi_neg1_q_exact']
    # The positive DFT of chi is tau * chi. Check exact coefficients in Z[z]/(z^p-1).
    for h in range(1,p):
        assert [chi[(pow(h,-1,p)*r)%p] for r in range(p)]==[chi[h]*v for v in chi]
    R=[0]*p;size=0;values=[];probes=[];scale=-sum(k*chi[k] for k in range(p))
    roots=[a for a in range(p) if (a*a+1)%p==0]
    assert len(roots)==1+chi[-1] and bool(roots)==(scale==0)
    if p%4==3 and p>3:
        # Reduced positive definite forms of fundamental discriminant -p.
        triples=[]
        for a in range(1,isqrt(p//3)+1):
            for b in range(-a,a+1):
                c,r=divmod(b*b+p,4*a)
                if not r and c>=a and not (b<0 and (abs(b)==a or a==c)):
                    triples.append([a,b,c])
        assert len(triples)*p==scale
        forms[str(p)]=triples
    for n in range(1,N+1):
        diff=[0]*(p+1)
        for j in range(1,n+1):
            if gcd(j,n)==1:
                diff[(j*p+n-1)//n]+=1
                size+=1
        for a,count in enumerate(accumulate(diff[:-1])):R[a]+=count
        V=[p*R[a]-size*a for a in range(1,p)]
        W=sum(chi[k%p]*M[n//k] for k in range(1,n+1))
        L=sum(v*c for v,c in zip(V,chi[1:]))
        assert L==scale*W
        # Accumulate the projected pen as a length-p polynomial modulo z^p - 1.
        bins=[0]*p
        for k in range(1,n+1):bins[k%p]+=M[n//k]
        poly=[0]*p
        for h,c in enumerate(chi):
            for r,b in enumerate(bins):poly[h*r%p]+=c*b
        assert poly==[W*c for c in chi]
        if n==40:examples.append(dict(p=p,chi=chi,errors_times_p=V,gauss_polynomial=poly,W=W,roots=roots))
        values.append((L,W));probes.append((V,W))
        if p==7 and n==40:assert V==[0,7,0,0,-7,0] and W==2 and size==490
    mismatch=[n for n,(a,b) in enumerate(values,1) if a!=p*b]
    farey.append([p,str(Q(scale,p)),sum(1 for a,b in values if a),len(mismatch),mismatch[0] if mismatch else '',str(Q(values[39][0],p)),values[39][1]])
    # Search all sign masks against W. Fit the scalar at n=1 only. Fix global sign by w_1=1.
    if p in (7,11,13):
        hits=[];nulls=0
        for rest in product((1,-1),repeat=p-2):
            w=(1,)+rest
            def dot(v):return sum(a*b for a,b in zip(v,w))
            gain=dot(probes[0][0])
            if not gain:nulls+=1;continue
            if all(dot(v)==gain*b for v,b in probes[1:16]):
                hits.append(dict(mask=''.join('+' if x==1 else '-' for x in w),gain=str(Q(gain,p)),holdout_errors=sum(dot(v)!=gain*b for v,b in probes[16:])))
        searches.append(dict(p=p,total=2**(p-2),zero_at_1=nulls,fit_1_to_16=hits))
save('projections.json',dict(order=40,examples=examples,reduced_forms=forms))
table('farey.csv',['prime','gain','nonzero_rows','unit_gain_failures','first_failure','weighted_error_at_40','mertens_at_40'],farey)
# Finite positive Fourier transform using a primitive L-th root in F_998244353.
mod=998244353
def transform(a,inverse=False):
    a=list(a);n=len(a);assert n&(n-1)==0 and (mod-1)%n==0
    j=0
    for i in range(1,n):
        bit=n//2
        while j&bit:j^=bit;bit//=2
        j^=bit
        if i<j:a[i],a[j]=a[j],a[i]
    m=2
    while m<=n:
        root=pow(3,(mod-1)//m,mod)
        if inverse:root=pow(root,-1,mod)
        assert pow(root,m//2,mod)==mod-1
        for i in range(0,n,m):
            u=1
            for k in range(i,i+m//2):
                l=a[k];r=a[k+m//2]*u%mod
                a[k]=(l+r)%mod;a[k+m//2]=(l-r)%mod
                u=u*root%mod
        m*=2
    if inverse:
        c=pow(n,-1,mod);a=[v*c%mod for v in a]
    return a
L=2*(B+1)
F=transform(f+bytes(B+1))
G=transform([v*v%mod for v in F],True)
T=transform([v*F[-j]%mod for j,v in enumerate(F)],True)
assert max(G)<=sum(f) and max(T)<=sum(f) and T[0]==sum(f)
assert sum(G)==sum(T)==sum(f)**2
assert all(G[i]==sum(f[k]*f[i-k] for k in range(i+1)) for i in list(range(1025))+[2026,10000,B-1])
assert all(T[h]==sum(f[k]*f[k+h] for k in range(B-h+1)) for h in [0,1,2,4,6,20,64,512,B-1])
# In the time domain reflection changes the second input. Removing phase breaks the identification.
assert G[2]!=T[2]
assert all(G[n]>0 for n in range(4,B+1,2))
twins=[p for p in range(2,B-1) if f[p] and f[p+2]]
assert T[2]==len(twins)
# All centered weights are exact via the unordered list of Fourier frequencies.
for n in range(4,1025,2):
    terms=[x for x in range(2,n) if f[x] and f[n-x]]
    assert sorted(2*x-n for x in terms)==sorted(n-2*x for x in terms)
    assert len(terms)==G[n]
# Coprime mask is reflection-invariant. Verify the finite local-factor comparator.
wheel=[]
for primes in [(2,3),(2,3,5),(2,3,5,7),(2,3,5,7,11)]:
    m=prod(primes);ids=[a for a in range(m) if gcd(a,m)==1]
    u=[int(gcd(a,m)==1) for a in range(m)]
    for h in range(m):
        a=sum(u[(h-j)%m] for j in ids);b=sum(u[(j+h)%m] for j in ids)
        assert a==b==prod(p-2+int(h%p==0) for p in primes)
        if h%2==0:assert Q(a,prod(p-2 for p in primes[1:]))==prod(Q(p-1,p-2) for p in primes[1:] if h%p==0)
    wheel.append(m)
# Square windows. The first interior entry has the Gaussian norm n^2+1.
sq=[]
for n in range(1,256):
    v=f[n*n+1:(n+1)**2]
    assert len(v)==2*n and sum(v)>0
    m=n*n+1
    # Evaluate the first position by the local exclusions at primes <= n, not by a primality lookup.
    assert v[0]==all(m%p for p in range(2,n+1) if f[p])
    sq.append([n,n*n,(n+1)**2,sum(v),v.index(1)+1,m,v[0]])
table('squares.csv',['n','left','right','primes_inside','first_prime_offset','first_value','first_is_prime'],sq)
pairs=[]
for n in range(4,B+1,2):pairs.append([n,G[n],T[n],int(f[n//2]),(G[n]+f[n//2])//2])
table('pairs.csv',['even_index','ordered_prime_sums','pairs_at_this_gap','diagonal','unordered_prime_sums'],pairs)
# Joint Legendre and quadratic tests with an independent signed phase.
# A weighted row sum at phase 0 counts the whole row. The first coordinate uses Fourier inversion.
for n in range(1,256):
    v=f[n*n+1:(n+1)**2];m=1<<(len(v)-1).bit_length()
    Y=transform(v+bytes(m-len(v)))
    assert Y[0]==sum(v) and sum(Y)%mod==m*v[0]
save('results.json',dict(prime_limit=B,primes=sum(f),modulus=mod,transform_size=L,even_targets=len(pairs),
    smallest_ordered_count=min(x[1] for x in pairs),twin_pairs=len(twins),last_twins=twins[-1],wheel_moduli=wheel,
    square_rows=len(sq),quadratic_hits=sum(x[-1] for x in sq),min_window=min(x[3] for x in sq),
    farey_prime_count=len(farey),farey_orders=N,masks=searches))
print((D/'results.json').read_text())
