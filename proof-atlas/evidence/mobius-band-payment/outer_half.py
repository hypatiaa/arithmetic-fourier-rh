"""Whole-shell exact projected payments for the full upper half. Run with sage -python."""
import json
import numpy as np
from sage.all import QQ
from band_certificate import mobius_sieve

SHELLS = [(2548,6494029,6496576),(496918,246928484461,246928492560),
          (496919,246928492561,246928981378)]

def threshold_trace(w,B,k):
    """Signed ordered sums with k*n*m<=t, for all t in the square shell."""
    D=B//2+1
    t0=B*B
    end=t0+2*B
    n=np.arange(D,B+1,dtype=np.int64)
    pre=np.concatenate(([0],np.cumsum(w,dtype=np.int64)))
    def at(t):
        hi=np.clip(t//(k*n),D-1,B)
        return int(np.dot(w[n],pre[hi+1]-pre[D]))
    events=np.zeros(2*B+1,dtype=np.int64)
    lo=np.maximum(D,t0//(k*n)+1)
    hi=np.minimum(B,end//(k*n))
    for offset in range(max(0,int((hi-lo).max())+1)):
        m=lo+offset
        use=m<=hi
        nn=n[use]
        mm=m[use]
        np.add.at(events,k*nn*mm-t0,w[nn]*w[mm])
    trace=at(t0)+np.cumsum(events,dtype=np.int64)
    assert trace[-1]==at(end)
    return trace

def moments(w,B):
    D=B//2+1
    t0=B*B
    ts=np.arange(t0,t0+2*B+1,dtype=np.int64)
    partial=np.cumsum(w,dtype=np.int64)
    v=int(partial[B]-partial[D-1])
    vL=partial[np.clip(ts//(3*D),D-1,B)]-partial[D-1]
    return v,vL,threshold_trace(w,B,2),threshold_trace(w,B,3)

def describe(arr,start):
    a=int(arr.argmin())
    b=int(arr.argmax())
    return dict(min=str(QQ(int(arr[a]))/6),max=str(QQ(int(arr[b]))/6),
                min_at=start+a,max_at=start+b,mean=str(QQ(int(arr.sum()))/(6*len(arr))))

def study(B,wlo,whi,mu):
    D=B//2+1
    t0=B*B
    end=t0+2*B
    n=np.arange(D,B+1,dtype=np.int64)
    # Reindex E_ab by outer multiples, computing inner signs from proper divisors.
    divsum=np.zeros(B+1,dtype=np.int64)
    for a in range(1,D):
        if mu[a]: divsum[((D+a-1)//a)*a:B+1:a]+=int(mu[a])
    w=mu[:B+1].astype(np.int64)
    assert np.array_equal(divsum[D:],-w[D:])
    uv,lv,A2,A3=moments(w,B)
    ui,li,I2,I3=moments(divsum,B)
    outer=6*uv**2+9*A2+8*A3
    cheap=15*uv**2+8*lv**2
    flat=np.full(len(lv),23*uv**2,dtype=np.int64)
    cheapPay=9*(ui**2-I2)+8*(li**2-I3)
    flatPay=17*ui**2-9*I2-8*I3
    assert np.array_equal(outer+cheapPay,cheap) and np.array_equal(outer+flatPay,flat)
    assert cheap.min()>=0 and flat.min()>=0
    for t in (t0,end):
        L=min(B,t//(3*D))
        if L>=D: assert 2*L*L<=t
        assert (B+1)**2<=4*D*D
    def report(lo,hi):
        sl=slice(lo-t0,hi-t0+1)
        V=lv[sl]
        return dict(cutoffs=[lo,hi],number=hi-lo+1,L_sum_range=[int(V.min()),int(V.max())],
                    outer_form=describe(outer[sl],lo),nested_payment=describe(cheapPay[sl],lo),
                    nested_completed_form=describe(cheap[sl],lo),
                    constant_payment=describe(flatPay[sl],lo),constant_completed_form=describe(flat[sl],lo))
    return dict(B=B,U_mu=uv,proper_divisor_sum=ui,full_shell=report(t0,end),window=report(wlo,whi))

def check_small(mu):
    for B in range(2,16):
        D=B//2+1
        t0=B*B
        for t in range(t0,(B+1)**2):
            L=min(B,t//(3*D))
            K=lambda q: sum((QQ(q//d)/d for d in range(1,q+1)),QQ(0))
            for i in range(1,D):
                ns=[n for n in range(D,B+1) if n%i==0]
                for j in range(1,D):
                    ms=[m for m in range(D,B+1) if m%j==0]
                    booked=flat=QQ(0)
                    for n in ns:
                        for m in ms:
                            k=K(t//(n*m))
                            e=QQ(5)/2+QQ(4)/3*int(n<=L and m<=L)-k
                            assert 0<=e<=QQ(3)/2
                            booked+=e
                            flat+=QQ(23)/6-k
                    assert 0<=booked<=K(t//(i*j)) and 0<=flat<=K(t//(i*j))

def main():
    mu=mobius_sieve(max(x[0] for x in SHELLS))
    check_small(mu)
    print(json.dumps([study(*args,mu) for args in SHELLS],indent=2))

if __name__=='__main__':
    main()
