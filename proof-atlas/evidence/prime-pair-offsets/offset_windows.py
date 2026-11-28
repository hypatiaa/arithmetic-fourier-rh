"""Sage 10.9. Directed fixed-point row budgets over whole intervals of constant isqrt."""
import json
from math import isqrt
import numpy as np
from sage.all import RealBallField, QQ, euler_gamma
R=RealBallField(128)
Z=R.pi()**2/6
L=10**6
H=10**18
ZLO=int((Z*H).lower().floor())
ZHI=int((Z*H).upper().ceil())
# Published signed-row enclosures, rounded out to integers.
# https://github.com/hypatiaa/arithmetic-fourier-rh/blob/13ae40e98873b86b2bb97cb0532febc241be4867/proof-atlas/evidence/prime-first/SAGE.txt
WINDOWS=[(6494029,512,597),(246928484461,-35699,-35043)]

def sieve(b):
    sp=np.zeros(b+1,dtype=np.int64)
    mu=np.ones(b+1,dtype=np.int8)
    om=np.zeros(b+1,dtype=np.int8)
    for p in range(2,b+1):
        if sp[p]: continue
        v=sp[p::p]
        v[v==0]=p
        mu[p::p]*=-1
        om[p::p]+=1
        if p*p<=b: mu[p*p::p*p]=0
    return sp,mu,om

def rows(ps,ns,g,l,u,erase=False):
    """Rows anchored at gp, columns gn. Return lower and upper integer micro-units."""
    ns=np.asarray(ns,dtype=np.int64)
    ps=np.asarray(ps,dtype=np.int64)
    if not len(ns):
        return [0]*len(ps),[0]*len(ps)
    reciprocal=sum(H//int(n) for n in ns)
    bottom,top=[],[]
    # K(floor(t/(g^2 pn))) jumps by sigma_{-1}(k) at k.
    # All products in this study have quotient at most 3 (allow 4 as a guard).
    kmax=u//(g*g*int(ps.min())*int(ns.min()))
    assert kmax<=4
    def kernel12(t):
        total=np.zeros(len(ps),dtype=np.int64)
        for k,weight in enumerate([12,18,16,21][:kmax],1):
            counts=np.searchsorted(ns,t//(g*g*k*ps),side="right")
            if erase: counts-=g*g*k*ps*ps<=t
            total+=weight*counts
        return total
    lower_kernel,upper_kernel=kernel12(l),kernel12(u)
    for idx,prime in enumerate(ps):
        p=int(prime)
        low=reciprocal-(H//p if erase else 0)
        high=low+len(ns)-int(erase)
        den=H*H*g*g*p
        lower=(ZLO*l*low*L)//den-((int(upper_kernel[idx])*L+11)//12)
        upper=-((-ZHI*u*high*L)//den)-(int(lower_kernel[idx])*L//12)
        bottom.append(lower)
        top.append(upper)
    return bottom,top

def example_row(t,ps,n,mu,omega,sp,shell):
    p=int(ps[0])
    def weight(n):
        den=p*int(n)
        h=t//den
        return Z*t/den-R([0,12,30,46,67][h])/12
    need=sum((weight(q) for q in ps if q!=p),R(0))
    original=need
    demand_lo,demand_hi=rows(np.array([p]),ps,1,t,t,True)
    assert (R(demand_lo[0])/L).upper()<=need.lower() and need.upper()<=(R(demand_hi[0])/L).lower()
    for factor in (2,3,5):
        candidates=n[shell&(mu==1)&(omega==2)&(sp==factor)]
        direct=sum((weight(v) for v in candidates),R(0))
        clo,chi=rows(np.array([p]),candidates,1,t,t)
        assert (R(clo[0])/L).upper()<=direct.lower() and direct.upper()<=(R(chi[0])/L).lower()
        for v in candidates:
            w=weight(v)
            if need.upper()<w.lower():
                assert need.lower()>0
                return dict(anchor=p,demand=str(original),last_endpoint=int(v),
                            last_factors=[factor,int(v)//factor],last_payment=str(need),last_capacity=str(w))
            assert need.lower()>w.upper()
            need-=w
    raise AssertionError("row still has demand")

def span(l,u):
    b=isqrt(l)
    assert isqrt(u)==b
    sp,mu,omega=sieve(b)
    n=np.arange(b+1)
    shell=(2*n>b)&(n<=b)
    ps=n[shell&(n==sp)]
    dl,du=rows(ps,ps,1,l,u,True)
    total235=0
    prior_lo,prior_hi=[0]*len(ps),[0]*len(ps)
    ledger=[]
    for p in [2,3,5,7,11,0,-1]:
        sem=(mu==1)&(omega==2)
        if p>0: cols=n[shell&sem&(sp==p)]
        elif p==0: cols=n[shell&sem&(sp>11)]
        else: cols=n[shell&(mu==1)&~sem]
        lo,hi=rows(ps,cols,1,l,u)
        paid_lo=sum(min(v,max(0,d-s)) for v,d,s in zip(lo,dl,prior_hi))
        paid_hi=sum(min(v,max(0,d-s)) for v,d,s in zip(hi,du,prior_lo))
        if p in (2,3,5): total235+=sum(lo)
        prior_lo=[a+b for a,b in zip(prior_lo,lo)]
        prior_hi=[a+b for a,b in zip(prior_hi,hi)]
        ledger.append(dict(least_factor=p,columns=len(cols),capacity=[sum(lo)/L,sum(hi)/L],
                           spent=[paid_lo/L,paid_hi/L],minimum_row_margin=min(s-d for s,d in zip(prior_lo,du))/L,
                           maximum_row_margin=max(s-d for s,d in zip(prior_hi,dl))/L))
    assert all(x>=y for x,y in zip(prior_lo,du))
    first=next(x['least_factor'] for x in ledger if x['minimum_row_margin']>=0)
    # A separate negative family with gcd exactly 2. Both reduced endpoints are odd.
    half=(4*n>b)&(2*n<=b)&(n%2==1)
    halfp=n[half&(n==sp)]
    half3=n[half&(mu==1)&(omega==2)&(sp==3)]
    gl,gu=rows(halfp,half3,2,l,u)
    # For n=floor(t/a), log n+gamma <= H_n <= log n+gamma+1/n.
    # Replacing log n by log(t/a) costs at most 1/n on either side; n>=B.
    nz=np.flatnonzero(mu[1:])+1
    logs=sum((int(mu[a])*R(int(a)).log() for a in nz),R(0))
    m=sum(int(mu[a]) for a in nz)
    aa=m*(R(l).union(R(u)).log()+R(euler_gamma))-logs+R(-1).union(R(1))
    # Coarse lower diagonal for the inner half, direct lower for upper half.
    ds=n[shell&(mu!=0)]
    k=u//(ds*ds)
    assert max(k)<=4
    k12=np.array([0,12,30,46,67])
    diag_slope=Z*sum((1/R(int(d))**2 for d in ds),R(0))
    diag=R(len(nz)-len(ds))/4 + l*diag_slope-R(int(k12[k].sum()))/12
    inner=nz[2*nz<=b]
    diag_upper=len(inner)*(3+R(u).log())-2*sum((R(int(a)).log() for a in inner),R(0))
    diag_upper+=u*diag_slope-R(int(k12[l//(ds*ds)].sum()))/12
    return dict(cutoffs=[l,u],B=b,primes=len(ps),first_fully_covering_bucket=first,
                prime_demand=[sum(dl)/L,sum(du)/L],ledger=ledger,example_at_start=example_row(l,ps,n,mu,omega,sp,shell),
                gcd_two=dict(primes=len(halfp),semiprimes=len(half3),capacity=[sum(gl)/L,sum(gu)/L],spent=0),
                unused_235_lower=(total235-sum(du))//L,A_lower=int(aa.lower().floor()),A_upper=int(aa.upper().ceil()),diag_lower=int(diag.lower().floor()),diag_upper=int(diag_upper.upper().ceil()))

def main():
    out=[]
    for start,smin,smax in WINDOWS:
        end=start+isqrt(start)-1
        l=start
        while l<=end:
            u=min(end,(isqrt(l)+1)**2-1)
            row=span(l,u)
            row['full_R_upper']=smax-2*row['A_lower']-row['diag_lower']
            row['full_R_lower']=smin-2*row['A_upper']-row['diag_upper']
            row['complement_235_less_square_lower']=row['full_R_lower']+row['unused_235_lower']
            assert row['full_R_upper']<0 and row['complement_235_less_square_lower']>0
            out.append(row)
            l=u+1
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
