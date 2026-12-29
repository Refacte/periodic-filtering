"""Exact identities and outward checks for the rectangular coefficient estimate."""
from fractions import Fraction as Q
from math import factorial
from flint import arb as B, ctx
assert __debug__
ctx.prec = 220
pi = B.pi()
e = B(1).exp()
x, y = B('3.82')**2, pi**2
a, b = B('.01'), B('.00046')
def value(u,v):
    return (u+v).sqrt()*(-a*(u-v)+b*(u**2-6*u*v+v**2)).exp()
def dx(u,v):
    return B('.5')/(u+v)-a+b*(2*u-6*v)
def dy(u,v):
    return B('.5')/(u+v)+a+b*(2*v-6*u)
assert B(8)*B('.957') > 2*B('3.82')
assert dx(0,y)>0 and dx(x,y)<0 and dy(x,0)>0 and dy(x,y)<0
assert value(x,0)>B('3.641') and value(0,y)>B('3.626') and value(x,y)>B('3.656')
assert x+y<25
print('PASS rectangular inverse distances', *(v.str(11) for v in (value(x,0),value(0,y),value(x,y))))
rho = (a*(x+y)+b*(x+y)**2)/2
assert rho<B('.26') and B('.26').exp()<B(2).sqrt()
assert B('3.62')*B('1.52').exp()/25 < 1
assert B('3.62')*B('1.52').exp()/16 > 1
eta = B('.9')**2/600+B('.000046')*B('.9')**4
r = B('3.619').sqrt()*e.sqrt()*(-eta).exp()
assert r>B('3.132')
print('PASS nonlinear exponent and unweighted spatial radius', rho.str(11),r.str(11))
# For each polynomial power, the exponent paid by the other inputs is bounded
# by m j^(m-1)(j-M). The derivative weight of a gap of two is 2m.
for m in (3,5):
    for j in range(2,101):
        for M in range(1,j):
            assert j**m-M**m<=m*j**(m-1)*(j-M)
    assert m*(Q(1,600) if m==3 else Q(-46,1000000))*2==(Q(1,100) if m==3 else Q(-46,100000))
# Inverse of I + c exp(-w L/2), including the weighted limiting multiplier.
for c in (Q(-5,4),Q(-1,4),Q(1),Q(5,4)):
    for L in (Q(1,8),Q(3,2),Q(-2,3)):
        d=[Q(m==0)+c*(-L/2)**m/factorial(m) for m in range(25)]
        v=[1/d[0]]
        for p in range(1,25):
            v.append(-sum(v[l]*d[p-l] for l in range(p))/d[0])
            assert sum(v[l]*d[p-l] for l in range(p+1))==0
print('PASS weight derivative factors, 9900 majorants, 288 weighted inverse convolution identities')
s=B('.2805')
assert s/(1-(-s).exp()) < B('1.147')
assert 3*s < B('.9')
beta=-3*((3*B('1.147')).sqrt()/B('3.13')).log()
assert beta > B('1.569')
A=2*pi*pi
def nu(d):
    return B('1.568')*d-(d*e*A/B('.28')).log()
assert (-B('1.568')+1/B('4.3')).exp() < B('.27')
assert B('1.568')>1/B('4.3')
assert nu(B('4.3'))>B('.02')
assert nu(B('4.8'))>B('.70')>B(2).log()
assert nu(B(5))>B('.97')
print('PASS clock, terminal and cutoff exponents', beta.str(10), *(nu(B(d)).str(11) for d in ('4.3','4.8','5')))
assert 2*(5*e*A/B('.28')).log() < B('13.731')
assert Q(26,10)*Q(588,100)==Q(15288,1000)
assert 27-2*Q(588,100)==Q(1524,100)
assert B('15.24')-B('13.731')>B('1.5')>B(4).log()
print('PASS stationary sampling exponents for 10K sites and ceil(2.6K) readings')
