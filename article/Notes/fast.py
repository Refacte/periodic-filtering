"""Scalar and problem-specific checks for the fast-gap proof. No prefix arrays."""
from fractions import Fraction as Q
from flint import arb,ctx
from locate import terms,parse,screen,ball
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=256

# The elementary two-step constants. All values are true upper bounds.
u=Q('.001')
q=u*u/16
assert 1-2/arb(1).exp() > ball('1/4')
assert Q('.312')**2+u*u+Q('.0017')<1
assert (2*u)**2+Q('.312')**2<1
assert ball('.01').exp()<2
assert ball('.502').exp()<2
assert 1-Q('1/2')/(1-Q('.312')-2*u)>Q('1/4')
assert 96*u<Q('1/2') and 32*u<1
assert 8*u*u/32<Q('.01')**3
assert 5*u/2/(1-u/2)<Q('.003')
assert 5*((1-Q('.312'))**2-Q('.003'))>2
assert (6*q)**4<=q and Q(1,4)+Q(11,16)<1
assert 5/(1-u/2)<6 and 25*u**4/256<Q('.01')
print('PASS two-step and affine constants')

poles=[('.001',1),(43,1,62000000000)]
h=999444758
sc=screen(poles)
assert sc['candidates']==list(range(h,h+4))
rows=terms(parse(poles))
def moment(j):
    return sum(c*(-r*j).exp() for r,a,c in rows)
q=ball('1.7e-17')
g=ball('3.5e-18')
assert moment(h+1)<q*moment(h)
assert 16*moment(h-1)<g*moment(h-2)
assert 43**2*16*q<ball('1e-6')
assert 16*q<ball('2.721e-16')
assert g<16*q
T=(32*43*g**2).root(3)
err=T**2+25*q*q+(6*q)**4+10*q/(1-5*q)*(10*q+6*43*T+200*43**2*q**2)
assert err<ball('7e-22')
assert 5*ball('.7')**2>2
assert (5*q)**4*arb(43).exp()<ball('1.75')*ball('1.95')**2
print('PASS fast exterior force',h,'affine remainder',err.str(12))

# Normalize by the slow amplitude at h+1.
a=(arb(2).log()*62000000000-ball('42.999')*(h+1)).exp()
def density(v):
    return (-ball('.001')*v).exp()+a*(-43*v).exp()
assert density(ball('.982'))<ball('1.01')
assert density(arb(3))>ball('.99')
assert Q('.99')*Q('.335')*(1-Q('.312'))/2>Q('.11')
assert Q('.188')*(Q('1.01')/2+Q('.018')*Q('1.01')/(1-Q('.188')))<Q('.10')
print('PASS remote singleton',h+2,'depth > 0.0002999999999997')
