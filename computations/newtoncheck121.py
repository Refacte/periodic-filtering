"""Inexact Newton recurrence under the scalar-fold and prior jet premises."""
from pathlib import Path
from flint import arb as B, ctx
import re
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=256
lines=Path('transwide118.log').read_text(encoding='utf-8-sig').splitlines()
def item(tag):
    return B(re.findall(r'\[[^]]+\]',next(v for v in lines if v.startswith(tag)))[0])
assert item('radius power 12 terminal residual')<B('4e-67')
assert item('max residual')<B('2e-68') and item('fold residual')<B('4e-80')
b=B('.01')
tau=B('1e-36')
cap=B('1e6')
assert 1+3*b<B('1.1') and 2+b<3
assert 3000*2*6*B('3.2').exp()<cap
assert (B('3.9')+B('5.2'))*6*B('6.3').exp()<cap
assert 9*(B('4e-67')+B('1e-76'))<B('4e-66')
tail=B(2)**-229*cap
res=B('4e-66')+tail+B('1e-60')
I=B('1.5e10')
assert I*res<B('2e-50')
assert tau+2*b/3<b
assert 9*cap/b**2<B('1.6e11')
assert cap/(b-tau)<B('2e8')
# A current ordinary derivative block at the proposal is identity through 229.
assert tail/b+B('1e-60')/b+B('1.6e11')*tau<B('2e-25')
print('PASS scalar residual and initial error',res.str(8),(I*res).str(8))
a=B('2e-50')
for j,p in enumerate([100,160,270,500,940]):
    loss=I*3000*B(10)**(-p)
    v=I*(B(10)**11*8/10)*a*a+loss
    assert a+B('2e-50')<tau and v<a
    print('PASS Newton step',j+1,'power',p,'correction',(a+v).str(8),'error',v.str(8))
    a=v
assert a<B('5e-927') and B('2e8')*a<B('1e-918')
print('PASS final raw residual',(B('2e8')*a).str(8))
