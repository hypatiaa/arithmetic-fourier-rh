"""Exact Sage certificate for the proper-divisor payment in the two-band obstruction."""
import json
from math import isqrt
import numpy as np
from sage.all import QQ, divisors, moebius

SHELLS = (2548,496918,496919)

def mobius_sieve(n):
    out = np.ones(n+1,dtype=np.int8)
    primes = np.ones(n+1,dtype=bool)
    primes[:2] = False
    for p in range(2,n+1):
        if primes[p]:
            primes[p*p::p] = False
            out[p::p] *= -1
            out[p*p::p*p] = 0
    out[0] = 0
    return out

def K(n):
    return sum((QQ(n//j)/j for j in range(1,n+1)),QQ(0))

def certificate(mu, B, direct=False):
    m = B//100
    t0,t1 = B*B,(B+1)**2-1
    assert m and 10000*m*m<=t0<=t1<=11000*m*m
    x,y=75*m,76*m
    a=np.arange(1,38*m+1,dtype=np.int64)
    c=y//a-x//a
    assert np.all(a*c<=38*m)
    assert np.all((a*c)[c>=2]<=2*m)
    v=int(mu[x+1:y+1].sum())
    u=int(mu[62*m+1:63*m+1].sum())
    signs=mu[1:38*m+1]
    Hpos=int(c[signs==1].sum())
    Hneg=int(c[signs==-1].sum())
    assert Hpos-Hneg == -v
    assert 2*a.max() < 2*(62*m+1)
    # If c_a or c_b >=2, then (a*c_a)*(b*c_b)<=76*m*m.
    # Thus K>=floor(t/(a*b))>=131*c_a*c_b, better than the c_a=c_b=1 case.
    assert 131*76*m*m<=t0
    worst=[]
    for domain in (np.ones(len(a),dtype=bool),signs!=0):
        d=int(a[(c==1)&domain].max())
        levels=[t0//(d*d),t1//(d*d)]
        # Among the single-incidence endpoints, kernel is smallest at (d,d).
        assert max(levels)<12 and K(max(levels))<131
        worst.append(dict(endpoint=d,kernel_levels=levels,
            exact_max_booked_fraction_at_ends=[str(QQ(3)/2/K(k)) for k in levels]))
    if direct:
        # Independent enumeration over upper integers and their proper divisors.
        proper=sum((sum(moebius(d) for d in divisors(n) if d<n) for n in range(x+1,y+1)),0)
        assert int(proper)==Hpos-Hneg
        # Independent ordered-pair replay for the actual outer square and inner reservation.
        left=list(range(62*m+1,63*m+1))
        right=list(range(x+1,y+1))
        bands=left+right
        kv={1:QQ(1),2:QQ(5)/2}
        for t in (t0,t1):
            raw=sum((int(mu[i])*int(mu[j])*kv[t//(i*j)] for i in bands for j in bands),QQ(0))
            assert raw==(5*(u+v)**2-3*v*v)/QQ(2)
        active=[(int(mu[i]),int(c[i-1])) for i in a if mu[i] and c[i-1]]
        val=sum(xc*yc*xs*ys for xs,xc in active for ys,yc in active)
        assert val==v*v
    return dict(B=B,m=m,cutoffs=[t0,t1],u=u,v=v,
        positive_incidence_mass=Hpos,negative_incidence_mass=Hneg,
        inner_positive_signed_pair_units=Hpos**2+Hneg**2,
        inner_negative_signed_pair_units=2*Hpos*Hneg,
        band_form=str(QQ(5*(u+v)**2-3*v*v)/2),
        net_inner_payment=str(QQ(3*v*v)/2), completed_form=str(QQ(5*(u+v)**2)/2),
        largest_fraction=[dict(domain=tag,**record) for tag,record in zip(
            ('all inner entries','nonzero Mobius entries'),worst)])

def main():
    mu=mobius_sieve(max(SHELLS))
    result=dict(shells=[certificate(mu,B,direct=B==2548) for B in SHELLS])
    negatives=[]
    for m in range(1,201):
        neg=int(mu[62*m+1:63*m+1].sum())+int(mu[75*m+1:76*m+1].sum())
        v=int(mu[75*m+1:76*m+1].sum())
        if 5*neg**2<3*v*v:
            negatives.append(100*m)
    result['negative_scales_in_first_200']=len(negatives)
    result['first_negative_examples']=[certificate(mu,B,direct=True) for B in negatives[:3]]
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
