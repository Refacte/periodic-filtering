"""Extend only the replacement disk and the scalar frame bound. Same upper solution and actual comparison tubes."""
from pathlib import Path as P
from hashlib import sha256
from flint import arb as B,ctx
from math import factorial
import wide118 as w
assert __debug__ and sha256(P('wide118.py').read_bytes()).hexdigest()=='89c162875c70a713d9c820be32cf7b71a20a20b73ef24d9a7a2e1df6961b22bc'
w.inputs()
a=w.seed()
cap=w.chart('.0028','.0277',2001,w.low(a,'.0028'))
assert cap<B('.154')
J,M,K=2450,21000,279
r=B(1)/4096
x=r*J/M
b=B('.02768')
u=B('.001')
h=x/(1-x)
L=(1-2*(1-u).log())/(1-2*h)
assert (b*b+h)*L*(L*h).exp()<u
assert (b*b+h)*2*(L*h).exp()/(1-u)/(1-2*h)<B('.002')
assert b/(1-u).sqrt()<B('.0277') and cap/(1-x/B('.0028'))<B('.16')
assert b<B('.038') and B('1.155')/(b*B(M).sqrt())<B('.30')
j=B(J)
A=5*B('1.187')**2+B('1.1')*(3*B('.6')+B('.01'))
C=B('1.1')*(28*B('.6')+B('.04'))
assert J*r<B('.6') and (A+C)/(1-C/j)<28
assert 320-K-28==13 and 13*(J-10)>10*J and K+1<312
assert (1000-K-28)*(M-600)>600*M
assert 2*100/(1-B('.30'))<1200
assert 2*(K+1)*B('1.5e10')/B('.81')<B('1.04e13')
print('PASS spatial and shifted disk, cap',cap.str(10),'frame charge',( (A+C)/(1-C/j) ).str(10))
for k in range(228,K+1):
    eta=(B(M)/J)**(k+5)*2*M*(B('1.155')/(b*B(M).sqrt()))**2002
    assert 9*eta<B('1e-56') and 18*eta*B('1.04e13')<B('1e-600')
    f=(2*B.pi()**2)**k/(factorial(k-3)*226*227*B('4503063779'))
    output=f*4096**k*18*88008*eta/B('.81')
    if k>=272:print('replacement k',k,output.str(10))
    assert output<B('.3')
print('PASS infinite replacement through k=279')
