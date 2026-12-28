"""Check every scalar margin of the additional radius solve after the site replay."""
from flint import arb as B,ctx
from fractions import Fraction as F
if not __debug__:raise ValueError
ctx.prec=260
r=B(2)**-11
J=2450
t=B('.612')
assert B('1.02')*J*r/(1-r)<2*t
assert 3+2*(B(J).log()-B('.98').log()+t-(2-t.sinh()/t).log())<B('.02')*J
assert t.exp()/(B('.98')*J*(2-t.sinh()/t))<B('.029')**2
assert 2*B('.029')**2<B('.002')
assert 2*(100*r)**63/(1-100*r)<B('6e-83')
assert B('.207')*(r/B('.007'))**63/(1-r/B('.007'))<B('4e-74')
assert (B('1.916').exp()*(B('.00324').exp()-1))<B('.023')
assert (B('-3.8').exp()*B('.00648').exp())<B('.03')
assert B('.207')*(B('.02661')/B('.04'))**270/(1-r/B('.007'))<B('3.58e-49')
print('PASS enlarged time, rate, chart, local spatial tail')
# The near-radius logarithm at the chosen center is checked directly by larger119.py.
d=F('1e-36')
assert 3+2*10+F('2e-80')<F('.02')*2450
assert F('6e-83')*10+F('1e-80')<F('2e-80')
assert 3*F('.029')*d+F('.02660')<F('.02661')
assert F('.02660')*(1+F('2.1')*2450/2047)*F('.001')**2*F('6e-83')<F('1e-89')
assert 3000*10**5*F('6e-83')/(F('.001')-F('6e-83'))<F('2e-71')
assert 10**4*F('6e-83')/(F('1e-7')-F('6e-83'))<F('1e-71')
assert 6*10**5<10*10**6
chart=3*F('1.11e-116')*2**229/1000
E=F('1.3e-48')
assert 3*(chart+F('3.58e-49')+F('4e-74')+F('1e-76')+5*d*d)<E
A=10**9*d*d+F('1e-69')
A0=10**20*(4*d)**2+F('1e-69')
L=2*10**9*d+F('1e-60')
rho=F('4e-43')
assert 270000*E+166000000*A<rho and 166000000*L<F('4e-19')
b=270000*F('3.4e-48')+166000000*F('1.2e-49')
assert b<F('2.1e-41') and b+F('.09')*d+rho<d
fold=8*(14*F('1e-80')+10*rho+A0)
assert fold<F('3.21e-41') and 2*fold/d<F('.000065')
print('PASS local state and fold contractions, position radius 1e-36')
err=77000000*A+88000*E+F('.501')*8*A0
assert A<F('2e-63') and A0<F('2e-51')
assert err<F('1.15e-43')
assert err*72*10**601+10**440+40<83*10**558
assert err*128*10**603+10**440+40<15*10**561
print('PASS projected error below 1.15e-43 and absolute readout bounds 8.3e559, 1.5e562')
