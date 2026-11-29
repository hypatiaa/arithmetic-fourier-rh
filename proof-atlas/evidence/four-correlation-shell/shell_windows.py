"""Sage 10.9. Compute every cutoff in each complete shell with true Mobius signs."""
import json
from fractions import Fraction as F
from math import ceil, floor, isqrt
import numpy as np
from sage.all import RealBallField, euler_gamma

R=RealBallField(128)
HS=12*10**10
SS=10**6
h=F(-567299,720720)
# Pointwise S1 data from the prime-first certificate. The two diagonal intervals
# are for the original window and the complete shell. Sources are in COMPUTATION.md.
DATA=[
 (2548,6494029,6496576,512,597,(3042,3725),(2744,4015)),
 (496918,246928484461,246928492560,-35699,-35043,(646717,665400),(646210,665907)),
 (496919,246928492561,246928981378,-35699,-35043,(646422,665650),(646151,665910))]
ENDS={2548:[-91,9,78,17],496918:[14633,-7193,-8961,1430],496919:[14600,-7236,-9007,1388]}

def sieve(n):
    prime=np.ones(n+1,dtype=bool)
    prime[:2]=False
    for p in range(2,isqrt(n)+1):
        if prime[p]: prime[p*p::p]=False
    primes=np.flatnonzero(prime)
    mu=np.ones(n+1,dtype=np.int8)
    mu[0]=0
    for p in primes:
        mu[p::p]*=-1
        if p*p<=n: mu[p*p::p*p]=0
    return mu,primes

def bound_row(B,lo,hi,sl,su,primes):
    t0=B*B
    n=np.arange(t0,(B+1)**2,dtype=np.int64)
    rem=n.copy()
    num=np.ones(len(n),dtype=np.int64)
    for p0 in primes:
        p=int(p0)
        if p*p>n[-1]: break
        i=(-t0)%p
        v=rem[i::p]
        if len(v)==0: continue
        num[i::p]*=1-p
        v//=p
        while True:
            k=v%p==0
            if not k.any(): break
            v[k]//=p
    num*=np.where(rem>1,1-rem,1)
    # |prod(1-p)|<=n; all scaled arithmetic fits int64 in these windows.
    assert int(n[-1])*SS<2**63 and SS*len(n)<2**63
    low=np.cumsum(num*SS//n)
    high=np.cumsum(-((-num*SS)//n))
    def bounds_at(a):
        i=a-t0
        return (sl*SS+np.where(n>=a,low-low[i],high-high[i]),
                su*SS+np.where(n>=a,high-high[i],low-low[i]))
    l1,u1=bounds_at(lo); l2,u2=bounds_at(hi)
    lower=np.maximum(l1,l2);upper=np.minimum(u1,u2)
    w=slice(lo-t0,hi-t0+1)
    lower[w]=np.maximum(lower[w],sl*SS)
    upper[w]=np.minimum(upper[w],su*SS)
    assert np.all(lower<=upper)
    return lower,upper

def contributions(B,mu,M,harm):
    t0=B*B;t1=(B+1)**2-1
    x=B//4; first=39*x//40+1
    assert 4*x<=B<5*first and t0//x**2==t1//first**2==16
    assert t1//((B+1)*first)<5
    roots=[a for a in range(first,x+1) if mu[a]]
    D=sum(int(mu[a]) for a in roots)
    C=[]; hits=[]
    for j in (1,2,3,4):
        event=np.zeros(2*B+1,dtype=np.int64)
        base=clipped=0
        for a in roots:
            step=j*a; sign=int(mu[a]); top=t0//step
            # Pairs below the left endpoint hit every cutoff.
            initial=sign*(int(M[top])-int(M[B])) if top>B else 0
            base+=initial;clipped+=initial*(2*B+1)
            for b in range(max(top+1,B+1),t1//step+1):
                digit=sign*int(mu[b]); k=step*b
                event[k-t0]+=digit
                clipped+=digit*(t1-k+1)
        c=base+np.cumsum(event)
        assert sum(map(int,c))==clipped
        C.append(c); hits.append((base,[(int(d)+t0,int(event[d])) for d in np.flatnonzero(event)]))
    raw=err=0
    jump=np.zeros(2*B+1,dtype=np.int64)
    for a in roots:
        for d,s in ((1,1),(2,-1),(3,-1)):
            step=d*a; sign=s*int(mu[a]); top=t1//step
            raw+=sign*int(harm[t0//step]);err+=top
            for n in range(t0//step+1,top+1):
                jump[n*step-t0]+=sign*(HS//n)
    th=raw+np.cumsum(jump)
    return D,C,hits,th,err

def clipped_hits(lo,hi,base,events):
    n=hi-lo+1
    return base*n+sum(v*max(0,min(n,hi-t+1)) for t,v in events)

def trace(a,lo):
    imin=int(np.argmin(a)); imax=int(np.argmax(a))
    return dict(min=int(a[imin]),max=int(a[imax]),min_at=lo+imin,max_at=lo+imax,
                mean=str(F(sum(map(int,a)),len(a))))

def interval(lo,hi):
    return [floor(lo),ceil(hi)]

def small_complement(B,mu):
    """Direct interval for each small-shell complement cutoff using only its own weights."""
    from functools import lru_cache
    from sage.all import divisors,sigma
    t0=B*B; t1=(B+1)**2-1
    w=mu[:B+1].astype(np.int64).copy()
    for a in range(39*(B//4)//40+1,B//4+1):
        sign=int(mu[a])
        w[a]-=sign;w[2*a]+=sign;w[3*a]+=sign
    ii=np.flatnonzero(w)
    qs=np.array(sorted(set(range(B+1))|{t0//n for n in range(1,B+1)}),dtype=np.int64)
    counts=np.zeros(len(qs),dtype=np.int64)
    for i in ii:
        pos=np.searchsorted(qs,t0//(i*ii))
        np.add.at(counts,pos,w[i]*w[ii])
    # Fix once a downward-rounded coefficient for each reciprocal. Evaluate the
    # uncompressed K(q) by hyperbola summation, keeping its own error bound.
    aa=np.arange(1,t0+1,dtype=np.int64)
    hh=np.zeros(t0+1,dtype=np.int64)
    hh[1:]=np.cumsum(HS//aa)
    low=high=0
    for idx in np.flatnonzero(counts):
        q=int(qs[idx]);r=isqrt(q);kk=q//(r+1)
        left=aa[:r];right=aa[:kk]
        v=int(np.dot(q//left,HS//left))+int((hh[q//right]-hh[r]).sum())
        e=int((q//left).sum())+int((q//right-r).sum())
        m=int(counts[idx])
        low+=m*v+min(0,m*e); high+=m*v+max(0,m*e)
    del hh,aa
    @lru_cache(maxsize=None)
    def ds(n):
        return [int(d) for d in divisors(n) if d<=B and w[int(d)]]
    @lru_cache(maxsize=None)
    def sig(k):
        n=int(sigma(k))*HS
        return n//k,-((-n)//k)
    lower=[low];upper=[high]
    for t in range(t0+1,t1+1):
        for i in ds(t):
            q=t//i
            for j in ds(q):
                m=int(w[i])*int(w[j])
                v,u=sig(q//j)
                low+=min(m*v,m*u); high+=max(m*v,m*u)
        lower.append(low);upper.append(high)
    return np.asarray(lower,dtype=np.int64),np.asarray(upper,dtype=np.int64)

def study(data,mu,M,primes,harm):
    B,lo,hi,sl,su,dwin,dshell=data
    t0=B*B;t1=(B+1)**2-1
    D,C,hits,th,err=contributions(B,mu,M,harm)
    assert [int(c[lo-t0]) for c in C]==ENDS[B]
    bL,bU=bound_row(B,lo,hi,sl,su,primes)
    logs=sum((int(mu[n])*R(n).log() for n in range(1,B+1) if mu[n]),R(0))
    strip=h*D**2
    direct=small_complement(B,mu) if B==2548 else None
    def span(l,u,delta):
        z=slice(l-t0,u-t0+1)
        assert all(sum(map(int,c[z]))==clipped_hits(l,u,*e) for c,e in zip(C,hits))
        cc=[trace(v[z],l) for v in C]
        weighted12=sum((12//j)*v[z] for j,v in enumerate(C,1))
        hh=th[z]
        th_lo=F(int(hh.min())-err,HS);th_hi=F(int(hh.max())+err,HS)
        touched=2*hh-2*(HS//12)*weighted12
        touched_bounds=interval(F(int(touched.min())-2*err,HS)-strip,F(int(touched.max())+2*err,HS)-strip)
        ap=int(M[B])*(R(l).union(R(u)).log()+R(euler_gamma))-logs
        # Each H_floor(t/a) differs from log(t/a)+gamma by <=1/floor(t/a)<=1/B.
        aL=int((ap.lower()-1).floor());aU=int((ap.upper()+1).ceil())
        qL=2*aL*SS-bU[z];qU=2*aU*SS-bL[z]
        # The strip-touching contribution is 2TH - 2*sum Cj/j - hD^2.
        # Subtract it at the same t before taking extrema.
        assert qL.size==len(touched)
        factor=HS//SS
        comp=interval(F(int((qL*factor-touched).min())-2*err,HS)+strip,
                      F(int((qU*factor-touched).max())+2*err,HS)+strip)
        # Check the joint signed part including Delta, using the complement
        # enclosure with Cj signs, then retaining common-t dependence via Q.
        stripped=interval(F(int((qL*factor-2*hh).min())-2*err,HS)+delta[0],
                          F(int((qU*factor-2*hh).max())+2*err,HS)+delta[1])
        joint=interval(F(int(qL.min()),SS)+delta[0],F(int(qU.max()),SS)+delta[1])
        separate=interval(F(comp[0]+delta[0])-F(2*int(weighted12.max()),12)-strip,
                          F(comp[1]+delta[1])-F(2*int(weighted12.min()),12)-strip)
        direct_box=None
        if direct is not None:
            dcL,dcU=direct[0][z],direct[1][z]
            direct_box=interval(F(int(dcL.min()),HS),F(int(dcU.max()),HS))
            assert comp[0]<=direct_box[0]<=direct_box[1]<=comp[1]
            other=-2*(HS//12)*weighted12
            def direct_joint(yL,yU):
                return interval(F(int((dcL+yL).min()),HS)+delta[0]-strip,
                                F(int((dcU+yU).max()),HS)+delta[1]-strip)
            direct_stripped=direct_joint(other,other)
            direct_full=direct_joint(other+2*hh-2*err,other+2*hh+2*err)
            stripped=[max(stripped[0],direct_stripped[0]),min(stripped[1],direct_stripped[1])]
            joint=[max(joint[0],direct_full[0]),min(joint[1],direct_full[1])]
        return dict(cutoffs=[l,u],C=cc,
                    weighted_hit_total=str(F(sum(clipped_hits(l,u,*e)*(12//j) for j,e in enumerate(hits,1)),12)),
                    weighted_C_range=[str(F(int(weighted12.min()),12)),str(F(int(weighted12.max()),12))],
                    TH_range=[str(th_lo),str(th_hi)],both_touching=touched_bounds,
                    S1=interval(F(int(bL[z].min()),SS),F(int(bU[z].max()),SS)),A=[aL,aU],
                    Q=interval(F(int(qL.min()),SS),F(int(qU.max()),SS)),diagonal=delta,
                    complement_square_transferred=comp,complement_square_direct=direct_box,
                    joint_without_harmonic_components=separate,
                    joint_without_harmonic=stripped,minus_R=joint)
    return dict(B=B,D=D,strip_square=str(strip),window=span(lo,hi,dwin),whole_shell=span(t0,t1,dshell))

def direct_check():
    # Independent exact ordered-pair enumeration, summing the lifted complement.
    B=44; roots=[11]; lo=B*B; hi=lo+2*B
    mu,_=sieve(hi)
    H=[F(0)];K=[F(0)]
    for n in range(1,hi+1):
        H.append(H[-1]+F(1,n))
        K.append(K[-1]+sum((F(1,d)+(F(d,n) if d*d!=n else 0) for d in range(1,isqrt(n)+1) if n%d==0),F(0)))
    def lift(B,a):
        return [(a,1)]+[(n,-1) for n in range(B//2+1,B+1) if n%a==0]
    def vector(indices):
        v=[0]*(B+1)
        for a in indices:
            for n,j in lift(B//2,a):
                for i,k in lift(B,n): v[i]+=int(mu[a])*j*k
        return [(i,v[i]) for i in range(1,B+1) if v[i]]
    s=vector(roots); comp=vector(range(1,11)); allrows=[(i,int(mu[i])) for i in range(1,B+1) if mu[i]]
    hp=np.zeros(hi+1,dtype=np.int64);hp[1:]=np.cumsum(HS//np.arange(1,hi+1))
    D,C,events,_,_=contributions(B,mu,mu.cumsum(),hp)
    for j in range(1,5):
        brute=sum(int(mu[11])*int(mu[b])*max(0,min(hi-lo+1,hi-j*11*b+1)) for b in range(B+1,hi//(j*11)+1))
        assert brute==clipped_hits(lo,hi,*events[j-1])
    for t in (lo,lo+B,hi):
        pair=lambda v,w:sum(ci*cj*K[t//(i*j)] for i,ci in v for j,cj in w)
        weighted=sum(F(int(c[t-lo]),j) for j,c in enumerate(C,1))
        th=int(mu[11])*(H[t//11]-H[t//22]-H[t//33])
        assert pair(s,s)==h*D**2 and pair(s,allrows)==th-weighted
        assert pair(comp,comp)+2*th-2*weighted-h*D**2==pair(allrows,allrows)
    return dict(B=B,hit_interval=[lo,hi],direct_pair_cutoffs=[lo,lo+B,hi])

def main():
    limit=max(((b+1)**2-1)//(39*(b//4)//40+1) for b,*_ in DATA)
    mu,p=sieve(limit);M=mu.cumsum()
    H=np.zeros(limit+1,dtype=np.int64)
    H[1:]=np.cumsum(HS//np.arange(1,limit+1,dtype=np.int64))
    return dict(exact_check=direct_check(),shells=[study(d,mu,M,p,H) for d in DATA])

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
