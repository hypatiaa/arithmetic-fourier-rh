from sage.all import *
import json
R=RealBallField(176); C=ComplexBallField(176); I=C(0,1); pi=R.pi()
a=R(1382017)/2
t=R(12000701331193)/4
ss=(C(QQ(61)/50,t),C(QQ(-11)/50,t))
out=[]
D=10**18
for lo in range(0,1537,128):
    hi=min(1537,lo+128)
    sums=[C(0),C(0)]
    for i in range(lo,hi):
        w=R(i-768)/128
        z=a+(1+I)*w
        L=z.log()
        de=2*I*(pi*z).sin()
        for k,s in enumerate(ss):
            sums[k]+=(-s*L+pi*I*z*z).exp()/de
    fields=[]
    for y in sums:
        row=[]
        for v in (y.real(),y.imag()):
            rounded=v*D+R(1)/2
            n=rounded.lower().floor()
            assert n==rounded.upper().floor()
            row.append(str(n))
        fields.append(row)
    out.append({"lo":lo,"hi":hi,"direct":fields[0],"reflected":fields[1]})
print(json.dumps({"denominator":str(D),"blocks":out},indent=2))
