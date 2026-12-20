"""Replay the independent arithmetic routines, without loading a viewer or asserting BSD."""
from pathlib import Path
import json,runpy,hashlib
d=Path(__file__).resolve().parent
src=d/'replay/rz1-independent.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='70846091b025bd4844c5d3d8197fd61754c0fc5bfc7bbd96eb9842d95f573be1'
r=runpy.run_path(str(src))
ref=json.loads((d/'local/RZ1-reference.json').read_text())
a=list(map(int,r['AINVS']))
cp,kind=r['tamagawa_at_2'](a)
tors,counts=r['torsion'](a)
ds=r['descent'](a)
assert int(cp)==2 and int(tors)==4 and all(ds.values())
om,K,J=r['omega_stirling'](256)
out=dict(scope='Independent arithmetic functions only. Consistency check. Sha identification conditional.',torsion=tors,c2=cp,reduction=kind,identities=ds,omega=om.dyadic(),runs=[])
for row in ref['runs'][:5]:
    k,M,t,w=row['args']
    v=r['split_sum'](int(k),t,int(M),int(w))
    assert (v.lo,v.hi)==(int(row['lowerNumerator']),int(row['upperNumerator']))
    assert v.lo>0 or v.hi<0
    out['runs'].append(dict(name=row['name'],interval=v.dyadic(),reference_match=True))
    if w=='1':
        den=1<<int(k)
        assert v.lo>0 and om.lo>0
        lo=8*v.lo*den//om.hi
        hi=-((-8*v.hi*den)//om.lo)
        assert 0<lo<=den<=hi<2*den
        assert (lo,hi)==tuple(int(ref['quotientObservation'][i+'Numerator']) for i in ('lower','upper'))
        out['runs'][-1]['quotient_offsets_in_units_of_2^-256']=[lo-den,hi-den]
(d/'replay/RZ1-arithmetic.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print('Five interval matches. Tamagawa, torsion, four identities and three quotient checks passed.')

