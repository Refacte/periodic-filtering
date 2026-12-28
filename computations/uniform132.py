"""Constant checks for Sections 874–882. Finite stress tests do not prove the limiting inverse bound."""
from fractions import Fraction as Q
from math import factorial
from flint import arb as B,ctx
assert __debug__
ctx.prec=210
pi=B.pi()
e=B(1).exp()
assert (-4*B('.957')+pi).exp()<B('.52')
t=B('1.77')
assert t*t<pi and e*t*t<16
assert B('2.91')<t*e.sqrt()
x=B('.142')
assert 1-(x.exp()-1-x)/x>1/B('1.081')
assert (3*B('1.081')).sqrt()/B('2.91')<B('.62')
assert -3*B('.62').log()>B('1.43')
assert (-B('1.42')+B(1)/6).exp()<B('.29')
u=(6*e*2*pi*pi/B('.14')).log()
assert u<B('7.741') and B('1.42')*6-u>B('.77')
assert B(2).log()<B('.75')
assert 27-9-2*u>B('1.5') and B(4).log()<B('1.5')
print('PASS disk, tail, linear chain and uniform sampling exponents',u.str(10))
# Check inverse convolution at finite gaps in exact arithmetic. Include both signs.
for c in [Q(0),Q(-51,50),Q(-3,7),Q(2,3),Q(9,7)]:
    d=[Q(p==0)+c*Q((-1)**p,2**p*factorial(p)) for p in range(41)]
    b=[1/d[0]]
    for n in range(1,41):
        b.append(-sum(b[l]*d[n-l] for l in range(n))/d[0])
        assert sum(b[l]*d[n-l] for l in range(n+1))==0
        if c:
            assert b[0]*d[n]!=0
print('PASS 200 inverse-row identities including cancellation lost in unsigned estimates')
# Exact posterior disk, optimal affine estimator and sharp extremal agreement.
for i in range(1,11):
    s=Q(i,11)
    for j in range(12):
        eta=Q(j,11)
        a=(1-s*s)/(1+s*eta)**2
        z=(s+eta)/(1+s*eta)
        assert 0<a<=1-s*s
        for k in range(12):
            u=Q(k,11)
            center=(1-s*s)*u/(1-s*s*u*u)
            radius=s*(1-u*u)/(1-s*s*u*u)
            upper=abs(center-a*u)+radius+a*eta
            assert z-upper==s*(1-s*s)*(u-eta)**2/((1+s*u)*(1+s*eta)**2)
            assert (z==upper)==(u==eta)
print('PASS 1440 exact circle recovery and equality checks')
# Lower bound at repeated angles for the complex disk class, with arbitrary signs.
from flint import acb as C
for L,k in [(3,1),(4,3),(12,6),(23,9)]:
    r=B('.65')
    nodes=[r*C(B(2*(i%4))/5).exp_pi_i() for i in range(L)]
    eta=B('.3')
    def ext(z):
        h=C(1)
        for x in nodes:
            h*=x.conjugate()/r*(x-z)/(1-x.conjugate()*z)
        return (eta+h)/(1+eta*h)
    assert (ext(C(0))-(eta+r**L)/(1+eta*r**L)).contains(0)
    assert all((ext(z)-eta).contains(0) for z in nodes)
    assert all((abs(z**k*ext(z))-r**k*eta).contains(0) for z in nodes)
print('PASS repeated-angle indistinguishability on four test grids')
