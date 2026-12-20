"""Exact integer and rational checks for the congruent number comparison. No dependencies."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
from pathlib import Path
import csv,json
d=Path(__file__).resolve().parent
B=10000
def reduce_square(n):
    k=1
    i=2
    while i*i<=n:
        while n%(i*i)==0:
            n//=i*i
            k*=i
        i+=1
    return n,k
def squares(c):
    return [(c*k*k,1 if not k else 2) for k in range(isqrt(B//c)+1)]
def count(t,u):
    # Each independent nonzero coordinate has two possible signs.
    v=[0]*(B+1)
    zz=squares(u)
    for a,i in squares(1):
        for b,j in squares(t):
            if a+b>B: break
            for c,k in zz:
                if a+b+c>B:break
                v[a+b+c]+=i*j*k
    return v
def product():
    # Direct finite multiplication of q times the two Euler products.
    p=[0]*(B+1)
    p[1]=1
    for step in (8,16):
        for delta in range(step,B+1,step):
            for j in range(B,delta-1,-1):
                p[j]-=p[j-delta]
    return p
P=product()
counts={(t,u):count(t,u) for t in (2,4) for u in (8,32)}
def signed_coefficient(m,t):
    return sum(j*P[m-a] for a,j in squares(t) if a<=m)
# Independent witness search via primitive Pythagorean triples, then rational rescaling.
witness={}
for u in range(2,301):
    for v in range(1,u):
        if (u-v)%2==0 or gcd(u,v)!=1: continue
        a,b,c=u*u-v*v,2*u*v,u*u+v*v
        n,k=reduce_square(a*b//2)
        if n>B or n in witness: continue
        a,b,c=sorted([F(a,k),F(b,k),F(c,k)])
        assert a*a+b*b==c*c and a*b==2*n
        x=n*(c+a)/b
        y=2*n*x/b
        assert y!=0 and y*y==x**3-n*n*x
        assert [abs((x*x-n*n)/y),abs(2*n*x/y),abs((x*x+n*n)/y)]==[a,b,c]
        X=(x*x+n*n)**2/(4*y*y)
        assert X-n==((x*x-2*n*x-n*n)/(2*y))**2
        assert X+n==((x*x+2*n*x-n*n)/(2*y))**2
        witness[n]=[str(z) for z in (a,b,c,x,y)]
rows=[]
summary=Counter()
for n in range(1,B+1):
    if reduce_square(n)[1]!=1:continue
    m,t=(n,2) if n%2 else (n//2,4)
    r8,r32=(counts[t,u][m] for u in (8,32))
    even,odd=r32,r8-r32
    C=signed_coefficient(m,t)
    assert 2*C==even-odd
    if n%8 in (5,6,7): assert r8==r32==0
    if n in witness: assert C==0
    status='triangle' if n in witness else ('zero_only' if C==0 else 'excluded_by_Tunnell')
    summary[status]+=1
    summary['empty' if r8==0 else 'balanced_nonempty' if C==0 else 'unbalanced']+=1
    rows.append([n,m,t,r8,r32,even,odd,C,status,*witness.get(n,['']*5)])
assert {r[0] for r in rows if r[0]<=7 and r[7]==0}=={5,6,7}
assert 34 in witness
with (d/'counts.csv').open('w',newline='') as f:
    w=csv.writer(f)
    w.writerow('n m t R8 R32 even_z odd_z theta_coeff evidence a b c x y'.split())
    w.writerows(rows)
summary.update(squarefree=len(rows),limit=B,primitive_u_limit=300)
(d/'summary.json').write_text(json.dumps(dict(summary),indent=2)+'\n')
print(summary)
for r in rows:
    if r[0]<=7 or r[0] in (17,34,41,65):print(r)
