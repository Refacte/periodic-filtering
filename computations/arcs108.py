"""Rational margins of Sections 481-484. Needs assertions enabled."""
from fractions import Fraction as F
from math import factorial as fac
def lo(x):
    return sum(x**i/fac(i) for i in range(29))
def hi(x):
    assert 0<=x<30
    return lo(x)+x**29/fac(29)/(1-x/30)
def atanpair(q):
    x=F(1,q)
    a=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(16))
    return a,a+x**33/33
# Machin formula with alternating enclosures
a,b=atanpair(5)
c,d=atanpair(239)
P,U=F('3.14159'),F('3.14160')
assert P<16*a-4*d<16*b-4*c<U
rho=3*P/2
D=23*P/20
gam=F(1,5)
assert 1+2*sum(F(1,2**i*(2*i+1)) for i in range(1,11))+2*F(1,2**10*23)<F('1.5')
assert hi(F('.174'))<F('1.27')*rho*gam
assert F('.979')**2<1-gam**2<F('.98')**2
assert 2*U-rho*F('.979')<F('1.68') and F('6.28')-F('.98')*F('6.4')>0
assert 1-F('.84')**2/6>F('.88') and F('2.56')*F('.88')**2>F('1.9')
assert lo(F('1.2'))>F('3.32') and lo(rho*gam)>F('2.56')
a,b,c,d,h=map(F,['.664','-1.664','.98','6.28','1.9'])
assert h*(a*d+b*c)**2/(a*a+h*c*c)>F('5.406')>F('2.32')**2
assert lo(F('1.28'))>F('3.32')
assert 1-1/lo(F(2))>1/lo(F('.15'))
assert hi(F('.84'))<F('2.32')
assert (F('.445')+rho*gam/2)*D>15*gam
assert D*5>15
assert D*(F('.826')+F('.84'))/2>15*gam
print('PASS two arcs, short and long sectors and both radial interfaces, T=15')
print('PASS quadratic minimum exceeds 5.406. Log modulus on each junction exceeds .84')
