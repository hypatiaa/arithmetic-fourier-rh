"""Finite part of the 2-isogeny descent for E_34. See README for the theorem used."""
from math import isqrt
def group(generators):
    c={1}
    for a in generators:
        for b in list(c):
            m=a*b
            while m%4==0:m//=4
            while m%(17*17)==0:m//=17*17
            c.add(m)
    return c
b=-(34**2)
dual=-4*b
for x,y in [(0,0),(34,0),(-2,48),(-16,120)]:
    assert y*y==x**3+b*x
assert 289**2==17**3+dual*17
assert group([-1,34,-2])=={-34,-17,-2,-1,1,2,17,34}
squares={v*v%16 for v in range(16)}
for d in [2,34]:
    residues={(d*u**4+(dual//d)*v**4)%16 for u in range(16) for v in range(16) if (u|v)&1}
    assert residues=={2,8,10} and residues.isdisjoint(squares)
    print(d,sorted(residues))
assert group([17])=={1,17}
print('Image sizes 8 and 2, hence rank 2 by the 2-isogeny descent formula.')
