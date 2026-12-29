"""Scalar certificates for the common sharp tube and the finite signed block.
Inputs from sector133.py and reach133.py. Requires the analytic and physical hypotheses.
"""
from flint import arb as B,ctx
from math import factorial
assert __debug__
ctx.prec=272
J,M=2450,21000
r=B(1)/4096
a=r*J/M
A=2*B.pi()**2
b=B('4503063779')
def test(x,d,c,R,D,u,g,t,j,angle,price):
    h=x/(1-x)
    v=(1-2*(1-u).log())/(1-2*h)
    assert (d*d+h)*v*(h*v).exp()<u
    assert (d*d+h)*2*(h*v).exp()/((1-u)*(1-2*h))<g
    assert d/(1-u).sqrt()<R
    assert c/(1-x/D)<t
    assert B('1.06')**2*(1+2*t).exp()*(1+2+B('.8')+t)*B('1.03')<price
    assert 2*((2+B('.8'))*t+(1+t)*t)<price
    assert angle/(d*B(j).sqrt())<ratio
    assert 2*price/(1-ratio)<gap*coef
    assert t*(angle/(R*B(j).sqrt()))**642<B('1e-70')/j
    print('site, chart, ratio, allowance',j,t.str(6),ratio.str(5),price)
u0=B('.03248')
u1=B('.015536')
f=B('1.187')
g=B('1.155')
ratio=B('.74');gap=360;coef=6
test(r,u0,B('.333'),B('.03251'),B('.003'),B('.0015'),B('.003'),B('.37'),J,f,100)
assert f/B(J).sqrt()<B('.024')
assert 6*J*(f/(u0*B(J).sqrt()))**2002<B('1e-258')
ratio=B('.25');coef=B('.2')
test(a,u0,B('.333'),B('.03251'),B('.003'),B('.0012'),B('.0024'),B('.337'),M,g,26)
ratio=B('.514');gap=2400
test(a,u1,B('.085'),B('.01554'),B('.000885'),B('.0004'),B('.00055'),B('.09'),M,g,100)
assert 1000-543-33==424 and 424*(J-360)>360*J
assert 3375-543-33==2799 and 2799*(M-2400)>2400*M
assert B('2.4')*f*f+B('1.75')*J*r+B('.05')<5
assert 2*544*B('1.5e10')/B('.81')<B('2.1e13')
assert 1/(1-B('1e-600'))<B('1.001')
print("PASS 543 contraction gaps, substitution and reciprocal correction")
def price(k,u,L):
    W=A**k/(factorial(k-1)*b)
    q=B('.2')*M*(g/(u*B(M).sqrt()))**(L+1)
    eta=(B(M)/J)**(k+5)*q
    err=W*4096**k*18*88008*eta/B('.81')
    V=9*B(M)*B(M).sqrt()*W*(M/(J*r))**k*q
    return eta,err,V
for k in range(228,544):
    h,p,V=price(k,u0,2001)
    t,w,F=price(k,u1,6751)
    assert max(h,t)<B('1e-705') and 18*(h+t)*B('2.1e13')<B('1e-600')
    if k<=322:
        assert V<B('6.13e-7')
        X=p*(k-1)*(k-2)/(226*227)
        assert X<B('.00405')
        if k<=321:assert X<B('1.87e-6')
    assert w*B('1.001')<B('1.2e-29') and F<B('4e-33')
    if k in (322,543):
        print(k,'short eta, G error, V',*[a.str(8) for a in (h,p,V)])
        print(k,'long eta, G error, V',*[a.str(8) for a in (t,w*B('1.001'),F)])
assert 2/(1-B('.002161'))<B('2.006')
assert B('2.006')*B('6.13e-7')<B('1.23e-6')
assert B('2.006')*B('4e-33')<B('8.1e-33')
assert 2*B('1.2e-29')*544<B('1.31e-26')
assert (B('.707')+B('1.31e-26'))**2<B(4095)/8192
assert B('.707')**2<B(4095)/8192
print("PASS all 316 upper-jet tests, finite and signed errors and first-block allowance")

