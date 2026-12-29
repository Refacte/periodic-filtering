"""Rational stress checks for the tube, slot and signed proposal bounds.
The derivative estimates and analytic inputs to the inequalities are assumed.
"""
from fractions import Fraction as F
from math import factorial
assert __debug__
J,M=2450,21000
r=F(1,4096)
a=J*r
g=F('1.187')
assert g**2<F('.024')**2*(J-F('2.02'))
assert F('1.155')**2<F('.008')**2*(M-F('2.02'))
assert F('.6')*F('.024')/F('.27')+F('.052')*r+F('.0015')/J<F('.054')
assert F('1.1')*(28*r+F('.04')/J)<F('.01')
unsigned=(5*g*g+F('1.1')*(31*F('.6')+F('.05')))/(1-F('1.1')*(28*F('.6')+F('.04'))/J)
assert F('27.76')<unsigned<F('27.77')
print('PASS upper guards and unsigned transfer')
d=F('1.24')*r
assert d<F('.00031')
assert 1+F('2.4')*F('.024')**2<F('1.002')
rate=(F('4.4')+F('41.4')*F('1.002'))*d*d/(2*(F('.05')-d))
def transfer(cur,res):
    current=F(cur)*r+F(res)/J
    delay=F('.052')*r+F(res)/J
    shift=F('.013')*r+F('.0001')/J
    states=F('22.5')*F('1.002')*current+F('4.6')*delay+F('1.4')*shift
    return J*(F('.48')*d+F('1.1')*(states+rate))/F('.99')
piece=F('1.75')*a+F('.05')
new=transfer('.052','.0015')
assert transfer('.02','.001')<piece<new
assert F('4.851')<F('2.4')*g*g+new<F('4.852')
assert F('1.47')<new<F('1.471')
assert (F(M,J))**23>2*10**21
for K,h,m in [(543,'2.057',511),(361,'3.144',341)]:
    assert (F(M,J))**(K+5)<F(h)*10**m
print('PASS wider proposal surcharge exceeds old allowance, signed total below 4.852')
# Floor A < 2*pi^2 is used only with negative powers.
A=F('19.739')
assert 1/(1-r)<F('1.001')
assert r**2*542*541/A**2<F('.000045')
assert r*543/A<F('.007')
assert r**230*factorial(229)*4503063781/A**230<F('1e-675')
assert F('.155')*(r/F('.2'))**230/F('.2')<F('1e-669')
assert (1+F('.000045'))*F('1.001')+F('1e-660')<F('1.00105')
assert 2*F('1.00105')/(1-F(1,4095))<F('2.01')
q=F('.49')*F('.008')
assert (1+q)/(1-q)<F('1.01')
assert F('1.02')**3<(F('1.032')-F('.51')/J)**2
assert F('1.032')*F('1.016')*F('1.01')/F('1.5')<F('.72')
assert 136*543<272**2
assert (2*(1/F('.997839')-1))<F('.00434')
assert (2*(1/(1-F('5.3')/(M-1))-1))<F('.000505')
print('PASS projected predictor, frame and two Abel factors')
# Early-slot and sign adversaries in the telescoping argument.
from itertools import product
for h0,h1,h2,h3 in product([-3,-1,0,1,3],repeat=4):
    # C = Delta + D_0. The early perturbation h0 cancels at the next cut.
    Delta=F(11,7)
    C=Delta+h0
    assert C-(h0-h1)==Delta+h1
    p0,p1,p2=F(5,4),F(6,5),F(7,6)
    assert p0>p1>p2>1
    tail=p0*(h1-h2)+p1*(h2-h3)+p2*h3
    assert tail==p0*h1-(p0-p1)*h2-(p1-p2)*h3
    assert abs(h1-tail)<=2*(p0-1)*max(map(abs,[h1,h2,h3]))
print('PASS 625 exact early-slot and signed summation checks')

