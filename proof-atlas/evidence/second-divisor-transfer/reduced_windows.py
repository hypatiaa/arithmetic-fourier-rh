"""Exact traces of the second outer block of the first reduced kernel. Sage 10.9."""
import json
from math import isqrt,lcm
from sage.all import QQ,divisors
import numpy as np

WINDOWS=[(2548,6494029,6496576),(496918,246928484461,246928492560),
         (496919,246928492561,246928981378)]
S=lcm(*range(1,17))
SIG=[0]+[sum(S//int(d) for d in divisors(k)) for k in range(1,17)]
K=[sum(SIG[:k+1]) for k in range(17)]

def mobius(z):
    mu=np.ones(z+1,dtype=np.int64)
    prime=np.ones(z+1,dtype=bool)
    for p in range(2,z+1):
        if prime[p]:
            prime[p*p::p]=False
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    mu[0]=0
    return mu

def fast_block(weights,base):
    """Sum weighted K on the support [floor(B/4)+1,B], via dated product events."""
    B=base
    t0=B*B
    t1=(B+1)**2-1
    n=np.flatnonzero(weights)
    J=B//4+1
    assert min(n)>=J
    pref=np.concatenate(([0],np.cumsum(weights,dtype=np.int64)))
    def total(t,k):
        last=np.clip(t//(k*n),0,B)
        return int(np.dot(weights[n],pref[last+1]))
    changes=np.zeros(2*B+1,dtype=np.int64)
    qmax=t1//(J*J)
    assert qmax<=16
    value=last_value=0
    for k in range(1,qmax+1):
        value+=SIG[k]*total(t0,k)
        last_value+=SIG[k]*total(t1,k)
        first=np.maximum(J,t0//(k*n)+1)
        last=np.minimum(B,t1//(k*n))
        for j in range(max(0,int(np.max(last-first))+1)):
            cols=first+j
            take=cols<=last
            ni,mi=n[take],cols[take]
            np.add.at(changes,k*ni*mi-t0,SIG[k]*weights[ni]*weights[mi])
    assert value+int(changes.sum())==last_value
    return value+np.cumsum(changes)

def diag_floor(ts,a,counts):
    """Exact weighted diagonal of K(t/(c*a²)) using each bounded jump."""
    t0=int(ts[0])
    t1=int(ts[-1])
    delta=np.zeros(len(ts),dtype=np.int64)
    start=0
    for c,ws in counts.items():
        den=c*a*a
        top=t1//int(den.min())
        for k in range(1,top+1):
            lev=k*den
            start+=int(ws[lev<=t0].sum())*SIG[k]
            on=(t0<lev)&(lev<=t1)
            np.add.at(delta,lev[on]-t0,ws[on]*SIG[k])
    return start+np.cumsum(delta)

def stats(arr,base,scale=S):
    amin=int(arr.argmin()); amax=int(arr.argmax())
    return dict(min=str(QQ(int(arr[amin]))/scale),min_at=base+amin,
                max=str(QQ(int(arr[amax]))/scale),max_at=base+amax,
                mean=str(QQ(sum(map(int,arr)))/(scale*len(arr))))

def smallK(q):
    return sum((QQ(q//k)/k for k in range(1,q+1)),QQ(0))

def reduced_entry(t,B,a,b):
    D=B//2+1
    ns=range(((D+a-1)//a)*a,B+1,a)
    ms=range(((D+b-1)//b)*b,B+1,b)
    def k(i,j): return smallK(t//(i*j))
    def e(n,m): return QQ(5)/2+QQ(4)/3*int(3*D*max(n,m)<=t)-k(n,m)
    ch=sum((e(n,m) for n in ns for m in ms),QQ(0))
    return k(a,b)-ch-sum(k(a,m) for m in ms)-sum(k(n,b) for n in ns)

def study(B,lo,hi,mu):
    D=B//2+1; J=B//4+1
    ts=np.arange(B*B,(B+1)**2,dtype=np.int64)
    a=np.arange(J,D,dtype=np.int64)
    w=mu[a]
    h=(3*a<=B).astype(np.int64)
    z=np.zeros(B+1,dtype=np.int64)
    z[a]=w
    z[2*a]-=w
    z[3*a[h==1]]-=w[h==1]
    lifted=fast_block(z,B)
    partial=np.cumsum(mu[:B+1])
    L=ts//(3*D)
    low2=np.clip(L//2,J-1,D-1)
    low3=np.clip(L//3,J-1,B//3)
    assert low2.min()>=low3.max() and np.all(L<B)
    ss=int(np.dot(w,1+h))
    restricted_low=partial[low2]-partial[J-1]+partial[low3]-partial[J-1]
    target=(5*S//2)*ss**2+(4*S//3)*restricted_low**2
    rr=lifted-target
    # h_a=1+[3a<=B], so the factors of each a² in the projected signed diagonal are 1,2,3,4,6,9.
    q=w*w; hq=h*q
    diag=diag_floor(ts,a,{1:q,2:-2*q,3:-2*hq,4:q,6:2*hq,9:hq})
    sq=np.cumsum(mu[:B+1]**2)
    # l_a=[2a<=L]+[3a<=L]; the latter implies the former.
    ldiag=(sq[low2]-sq[J-1])+3*(sq[low3]-sq[J-1])
    diag-=(5*S//2)*int(np.dot(q,(1+h)**2))+(4*S//3)*ldiag
    old_u=int(partial[B]-partial[D-1]); old_l=partial[L]-partial[D-1]
    squares=(5*S//2)*old_u**2+(4*S//3)*old_l**2
    # An active second inner entry with no capacity for a nonnegative reservation.
    inner=next(i for i in range(J-1,J//2,-1) if mu[i]!=0)
    nums=range(((D+inner-1)//inner)*inner,B+1,inner)
    breaks={lo,hi+1}
    for x in [inner,*nums]:
        for y in [inner,*nums]:
            d=x*y
            breaks.update(k*d for k in range(lo//d+1,hi//d+1))
        j=3*D*x
        if lo<j<=hi: breaks.add(j)
    bs=sorted(breaks)
    vals=[reduced_entry(t,B,inner,inner) for t in bs[:-1]]
    assert max(vals)<0
    def report(start,stop):
        s=slice(start-B*B,stop-B*B+1)
        return {k:stats(v[s],start) for k,v in
                  [('second_outer',rr),('second_outer_diagonal',diag),('second_outer_off_diagonal',rr-diag),
                   ('projected_original_kernel',lifted),('projected_first_target',target),('first_completed_squares',squares),
                   ('first_squares_plus_second_outer',squares+rr)]}
    return dict(B=B,window=[lo,hi],common_2_columns=len(a),additional_3_columns=int(h.sum()),
                active_negative_inner_diagonal=dict(a=inner,mu=int(mu[inner]),multiples=list(nums),
                    range=[str(min(vals)),str(max(vals))],breaks=bs),
                original_window=report(lo,hi),whole_shell=report(int(ts[0]),int(ts[-1])))

def check():
    for B in range(4,16):
        mu=mobius(B)
        t0=B*B
        t1=(B+1)**2-1
        a=range(B//4+1,B//2+1)
        # Direct dense restricted matrix for a start, middle, and endpoint.
        for t in (t0,t0+B,t1):
            z=np.zeros(B+1,dtype=np.int64)
            s=l=0
            for i in a:
                z[i]+=mu[i]
                for n in range(((B//2+1+i-1)//i)*i,B+1,i):
                    z[n]-=mu[i]; s+=mu[i]; l+=int(3*(B//2+1)*n<=t)*mu[i]
            direct=sum(int(mu[i])*int(mu[j])*reduced_entry(t,B,i,j) for i in a for j in a)
            assert direct==QQ(int(fast_block(z,B)[t-t0]))/S-QQ(5)*int(s)**2/2-QQ(4)*int(l)**2/3

if __name__=='__main__':
    check()
    mu=mobius(max(x[0] for x in WINDOWS))
    print(json.dumps([study(*spec,mu) for spec in WINDOWS],indent=2))
