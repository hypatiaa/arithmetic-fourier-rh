"""Exact uniform bin certificate. Run with sage -python diagonal_bins.py."""
import json
from sage.all import QQ

B0=10**6
BINS=1024
SCALE=10**4
ZMAX=1+QQ(3)/B0
ZETA_LO=QQ(411)/250

def make_kernel(nmax):
    sigma=[QQ(0) for _ in range(nmax+1)]
    for d in range(1,nmax+1):
        for k in range(d,nmax+1,d):
            sigma[k]+=QQ(1)/d
    K=[QQ(0)]
    for value in sigma[1:]:
        K.append(K[-1]+value)
    return K

def certificate():
    assert sum(QQ(1)/(k*k) for k in range(1,101))+QQ(1)/101>ZETA_LO
    K=make_kernel(int((64*ZMAX).floor()))
    low=high=0
    per_quarter=[]
    dl_sum=ng_sum=0
    for j in range(BINS):
        l=QQ(j)/BINS
        r=QQ(j+1)/BINS
        # D(z/x^2) for x in (l,r], 1<=z<=ZMAX. D(y)>=1/4 for y>=1.
        dl=QQ(1)/4
        if l>=QQ(1)/8:
            dl=max(dl,ZETA_LO/r**2-K[int((ZMAX/l**2).floor())])
        neg=QQ(0)
        if l>=QQ(1)/4 and r<=QQ(1)/2:
            # C_a are 2a and possibly 3a. 3a cannot lie in L on this band.
            assert 9*QQ(1)/2*l>ZMAX
            choices=[]
            if r>QQ(1)/3: choices.append(0)
            if l<QQ(1)/3: choices.append(1)
            for h in choices:
                # The 2a indicator for L requires 3*x<=z. Including an endpoint
                # from a neighboring bin can only enlarge this upper estimate.
                l2=int(3*l<=ZMAX)
                kernel_terms={1:1,2:-2,3:-2*h,4:1,6:2*h,9:h}
                val=-QQ(5)/2*(1+h)**2-QQ(4)/3*l2
                for k,c in kernel_terms.items():
                    if c>0: val+=c*K[int((1/(k*r**2)).floor())]
                    if c<0: val+=c*K[int((ZMAX/(k*l**2)).floor())]
                neg=max(neg,-val)
        floor_dl=int((SCALE*dl).floor())
        ceil_ng=int((SCALE*neg).ceil())
        low+=floor_dl
        high+=ceil_ng
        dl_sum+=floor_dl
        ng_sum+=ceil_ng
        if (j+1)%(BINS//4)==0:
            per_quarter.append([dl_sum,ng_sum])
            dl_sum=ng_sum=0
    gap=QQ(low-high)/(SCALE*BINS)
    assert gap>0
    # |Q(y)-y/zeta(2)| <= 3 sqrt(y); a bin has two endpoints.
    error=6*QQ(low+high)/SCALE
    assert sum(QQ(1)/(n*n) for n in range(1,6))+QQ(1)/5<QQ(5)/3
    assert QQ(3)/5*gap-error/10**7>QQ(3)/10
    return dict(bins=BINS,bin_weight_denominator=SCALE,x_cutoff_for_defect='1/8',
                t_over_B_square_max=str(ZMAX),quarter_sums=per_quarter,
                delta_lower_average=str(QQ(low)/(SCALE*BINS)),
                negative_diagonal_upper_average=str(QQ(high)/(SCALE*BINS)),margin=str(gap),
                sqrt_B_error_coefficient=str(error),explicit_B_threshold=10**14)

if __name__=='__main__':
    print(json.dumps(certificate(),indent=2))
