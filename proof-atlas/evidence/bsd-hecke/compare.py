"""Finite checks for the two local BSD fixtures. Python, numpy, mpmath. No network."""
from pathlib import Path
import math, json, hashlib, csv
import numpy as np
import mpmath as mp
here=Path(__file__).resolve().parent
local=here/'local'
def read(p): return json.loads(p.read_text(encoding='utf8'))
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
B=read(local/'37a1-results.json')
R=read(local/'RZ1-reference.json')
mp.mp.dps=110
cutoffs=[32,128,512,2048,8192,32768]
primes=[]
for p in range(2,max(cutoffs)):
    if all(p%q for q in primes if q*q<=p): primes.append(p)
def count(p,h):
    # y^2+h*y=x^3-x, count roots by the exact histogram of y^2+h*y.
    x=np.arange(p,dtype=np.int64)
    counts=np.bincount((x*x+h*x)%p,minlength=p)
    return 1+int(counts[(x*x*x-x)%p].sum())
def square_extension(p,h):
    # Directly count over F_5[u]/(u^2-2) for p=5.
    assert p==5
    el=[(a,b) for a in range(p) for b in range(p)]
    def mul(x,y):return ((x[0]*y[0]+2*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def shift(x,y,k):return tuple((a+k*b)%p for a,b in zip(x,y))
    return 1+sum(shift(mul(y,y),y,h)==shift(mul(mul(x,x),x),x,-1) for x in el for y in el)
results={'scope':'exact counts and recurrences; numerical weighted sums and L checks only','curves':{}}
rows=[]
for label,N,h in [('RZ1',32,0),('37a1',37,1)]:
    coeff={1:1}
    pp=[]
    for p in primes:
        a=p+1-count(p,h)
        good=N%p!=0
        if good: assert a*a<=4*p
        else: assert a==(0 if N==32 else -1)
        c0,c1=1,a
        t0,t1=(2 if good else 1),a
        pk,j=p,1
        while pk<max(cutoffs):
            assert t1==c1-(p*coeff[pk//(p*p)] if good and j>=2 else 0)
            coeff[pk]=c1
            pp.append((p,j,pk,t1,c1))
            b=p if good else 0
            c0,c1=c1,a*c1-b*c0
            t0,t1=t1,a*t1-b*t0
            pk*=p
            j+=1
    def an(n):
        v=1
        for p in primes:
            if p>n:break
            power=1
            while n%p==0:
                power*=p
                n//=p
            v*=coeff[power]
        return v
    n25=square_extension(5,h)
    assert 26-n25==dict((k,t) for _,_,k,t,_ in pp)[25]
    assert (coeff[5],coeff[25],26-n25)==(-2,-1,-6)
    rate=2*mp.pi/mp.sqrt(N)
    def val(n):
        z=rate*n
        return 2*mp.mpf(an(n))/n*(mp.e1(z) if h else mp.exp(-z))
    v=mp.fsum(val(n) for n in range(1,251))
    out={'primes':len(primes),'prime_powers':len(pp),'Fp5_points':count(5,h),'F25_points':n25,'a_25':coeff[25],'A(25)':26-n25,'numerical_L_derivative' if h else 'numerical_L_value':mp.nstr(v,22)}
    if h:
        assert len(B['C_an_table'])==30
        assert all(an(e['n'])==e['a_n'] for e in B['C_an_table'])
        assert all(count(e['p'],h)==e['Np'] for e in B['A_point_counts']['table'])
        assert mp.mpf('0.305978')<v<mp.mpf('0.306022')
        out.update(bridge_coefficients_matched=30,bridge_prime_counts_matched=len(B['A_point_counts']['table']),inside_reviewed_bracket=True)
    else:
        for r in R['runs'][:3]:
            assert r['name'].startswith('L_E_1') and int(r['lowerNumerator'])<v*2**r['denominatorLog2']<int(r['upperNumerator'])
        q=R['quotientObservation']
        d=2**q['denominatorLog2']
        assert 0<int(q['lowerNumerator'])<=d<=int(q['upperNumerator'])<2*d
        out.update(numerical_inside_three_reference_intervals=True,reference_q_bounds_relative_to_one=[int(q['lowerNumerator'])-d,int(q['upperNumerator'])-d,q['denominatorLog2']],reference_standing=R['standing'])
    results['curves'][label]=out
    for X in cutoffs:
        T=math.log(X)
        beta=math.log(2*math.pi/math.sqrt(N))+float(mp.euler)
        def estimate(wrong=False):
            W=-math.fsum((c if wrong else t)*math.log(p)/k*(T-math.log(k)) for p,j,k,t,c in pp if k<X)
            return 2*W/T**2,2*(W-beta*T)/T**2
        raw,corrected=estimate()
        rows.append([label,X,raw,corrected,estimate(True)[1]])
with (here/'triangular.csv').open('w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['curve','X_exclusive','raw_2W_over_T2','linear_term_removed','negative_control_using_a_in_place_of_trace_with_linear_term_removed'])
    w.writerows(rows)
pins={n:h for h,n in (line.split() for line in (local/'audit-pins.sha256').read_text().splitlines())}
for name in ['EXACT','ANALYTIC']:
    fn='AUDIT_'+name+'.json'
    assert digest(here/'replay'/fn)==pins[fn]
    results['replay_'+name+'_byte_match_sha256']=pins[fn]
(here/'checks.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
print(json.dumps(results,indent=2))
