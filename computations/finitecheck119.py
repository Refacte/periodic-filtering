"""Audit scalar constants for the finite solve, exact high response and ambiguity.
Use alongside transwide118.py, its certified transcript and the chart estimates.
"""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
from flint import arb as B, ctx
if not __debug__: raise ValueError
ctx.prec = 350
J = 2450
# Independent checks on finite time neighborhoods and omitted tails.
x = F('.15')*F('1.12')
assert F(J,2**14-1)<F('.15') and (x+2/(J*F('.88')))/(1-x)<F('.21')
assert B('1.12')*(B('.168')/2+B('.168')**2/(3*(1-B('.168'))))+(3+2*(B(J).log()-B('.88').log()-B('.832').log()))/J < B('.115')
assert (B('.611').exp()-1)/B('.611')-1 < B('.379')
assert (3+2*(B(J).log()-B('.98').log()-B('.621').log()))/J < B('.009')
assert F(145,100)*J/(2**12-1) < F('.87')
assert B(J).log()-B('.55').log()-B('.13').log()<11
for p,D,t,cap,H in [(12,'0.007','6e-102','4e-93',F('.207')),
                    (14,'0.005','7e-140','2e-64',F('.068')*(F(23,14)**269))]:
    r=F(1,2**p)
    assert 2*(r*100)**63/(1-r*100)<F(t)
    assert H*(r/F(D))**63/(1-r/F(D))<F(cap)
assert F('.024')*F('1.87')*F('.001')**2*F('6e-102')/2<F('1e-107')
assert 3000*10**5*F('6e-102')/(F('.001')-F('6e-102'))<F('2e-90')
assert 10**4*F('6e-102')/(F('1e-7')-F('6e-102'))<F('1e-90')
print('PASS finite time, omitted slots, parameter and slope charges')
# Primary and true terminal estimates in the larger algebra.
base=3*(F('2.19e-61')+3*F('2e-116')+F('4e-93'))
assert base<F('6.58e-61')
def project(A,E,A0):return 70000000*A+70000*E+F('.501')*8*A0
def rates(d):
    return 10**9*d*d+F('1e-88'), 2*10**9*d+F('1e-80'),10**20*(4*d)**2+F('1e-88')
d=F('1e-46')
A,L,A0=rates(d)
assert base+3*(F('1e-76')+5*d*d)<F('6.6e-61')
assert project(A,F('6.6e-61'),A0)<F('4.63e-56')
assert 31*10**670*F('4.63e-56')+10**440+40<144*10**614
assert 12*10**673*F('4.63e-56')+10**440+40<556*10**616
# Repeat the nonlinear inclusions with a complex terminal forcing q.
Q=F('1e-59')
d=F('6e-52')
rho=F('2.1e-54')
A,L,A0=rates(d)
assert F('6.6e-61')+Q<F('1.07e-59')
assert 190000*F('1.07e-59')+130000000*A<rho
assert F('2.7e-60')+F('.09')*d+rho<d and 130000000*L<F('2e-34')
fold=8*(14*F('1e-80')+10*rho+A0)
assert fold<F('1.69e-52') and 2*fold/d<F('.57')
# Subtract the terminal error at the unshifted trial position before Cauchy.
assert 27*F('2e-80')+3*500*F('1e-107') < F('1e-77')
assert 2*base*d+F('1e-77')*d+15*d*d < F('1e-101')
assert project(A,F('1e-101'),A0)<F('1e-80')
assert F('1e-80')/Q==F('1e-21')
print('PASS two sharper caps, forcing ball, projected derivative error below 1e-21')
# Read the outward-printed scalar interval, independently use the row norm guard.
entry=[s for s in Path('transwide118.log').read_text().splitlines() if s.startswith('terminal row 0 ')]
assert len(entry)==1
row=B(entry[0].split(' ',3)[3])+B('0','1e-21')
assert B('58732.857')<row<B('58732.863')
assert B(70000)-row+2*B('1e-21')<11268
h,k=F('3.6e-60'),F('4.6e-60')
assert h+k<Q and 12*(h+k)+4*F('2.19e-61')+F('2e-116')<F('1e-58')
assert 3*10**671*58732*h-144*10**614>49*10**615
assert 10**674*(58732*k-11268*h)-556*10**616>17*10**618
for j,lo,hi,a,b in [(228,3*10**671,31*10**670,'5.51648e-677','5.51649e-677'),
                     (229,10**674,12*10**673,'1.54198e-679','1.54200e-679')]:
    lam=(2*B.pi()**2)**j*2**(12*j)*(j-1)*(j-2)
    lam/=factorial(j-1)*227*226*B('4503063780.4878928094','1e-8')
    assert lo<lam<hi
    assert B(a)<1/(lam*row)<B(b)
print('PASS exact single-degree sensitivity intervals and physical-prefix rectangle')
