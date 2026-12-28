"""Independent checks for 212–214, 218 and the physical 256-order extension.
Run with python -B jetcheck123.py. All inequalities use directed Arb bounds.
The new precision claim is conditional. This file does not create new samples.
"""
from flint import arb as B,ctx
from pathlib import Path
from math import factorial,gcd
from hashlib import sha256
import math,gzip,json
if not __debug__:raise RuntimeError("enable assertions")
ctx.dps=90
J,M,N=2450,21000,429
r=B(2)**-12
a=B('6381510e-12')/r
L=B('1.4e10')
# An independent transfer enclosure via log(1+u), with the negative square term kept.
t=B(2)**-17
f=B('1.75')*t+B('.05')/J
s=B(0)
for j in range(J,M):
    x=B('2.64')/(j-32)+f
    assert 0<x<1
    s+=x-x*x/2+x*x*x/3
assert s.exp()<560
print('PASS 212 logarithmic product',s.exp().str(8))
# Simple exact integer exponents for the two schedules.
T=B(10)
K0,L0,H0=B('3.1e18'),B('3.1e21'),B('1.1e24')
for steps in ([(p,None) for p in [127,197,336,614,1168]],[(130,175),(300,480),(835,1168)]):
    e=B('1e-68')
    for p,q in steps:
        b=(L0/2)*e**2+K0*T**(-p)
        assert b<e<B('1e-37')
        e=b if q is None else (L0/2)*(2*e+b)*b+(H0/6)*e**3+K0*T**(-q)
    assert e<B('3.11e-1150') and e*B('2e8')<B('6.22e-1142')
    print('PASS corrected solve',len(steps),'final bound',e.str(6))
def W(k):
    return (2*B.pi()**2/r)**k/(factorial(k-3)*226*227*B('4503063780.4878928094','1e-8'))
def eta(k,p,c):
    return (B(M)/J)**(k+p)*10**9*M*(B(c)**2/(B('.0259')**2*M))**1001
def price(k,p,c):
    h=eta(k,p,c)
    assert h*9<B('1e-56') and 18*h*B('1e13')<B('1e-600')
    return W(k)*h*9*2*(k+1)*88008/B('.81')
def rect(k):
    # Symmetry reduction, avoiding cot in the direct sum.
    m=N//gcd(N,k)
    y=sum((abs((B(2*i)/m).cos_pi())+abs((B(2*i)/m).sin_pi())) for i in range(m))/m
    assert y.overlaps(1/(m*(B.pi()/(4*m)).tan()))
    assert y<4/B.pi()
    return y
for k in range(3,247):
    cheap=price(k,33,'1.187')+W(k)*(B('2e-55')*a**N/(1-a**N)+B('2.04e-1106')/a**k)
    assert cheap<(B('.00054') if k<=245 else B('7'))
    if k in (245,246):print('PASS 214 and readout upper charge',k,cheap.str(7))
for n,p in enumerate([1106,1110,1114,1119,1123,1127,1131],246):
    delta=B('1.02')*T**(-p)
    for k in range(228,n):
        expr=price(k,33,'1.156')+W(k)*(B('2e-55')*a**N/(1-a**N)+delta*rect(k)/a**k)
        assert expr<B('.00054')
    d=delta/a**n if n<252 else B('2.2e-56')*a**N
    assert d<B('2.2e-56')
    obs=d*W(n)*B('.6144')**4
    assert obs>(B('.095') if n<252 else B('.000593'))
    print('PASS 218 last charge and next obstruction',n,expr.str(7),obs.str(7))
# New scalar radius. At R1, evaluate retained rate and spatial data directly.
g=B('1.033')
R1=g*r
R=2*r
def inp(path,h,compressed=False):
    v=Path(path).read_bytes()
    if compressed:v=gzip.decompress(v)
    assert sha256(v).hexdigest()==h
    return json.loads(v)
d,chart=inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8')
def pars(a):return 2*(a/B('.01'))**63/(1-a/B('.01'))
def terms(x,a,lo=0):
    assert len(x)==63
    return sum(abs(B(x[i]))*(a*65536)**i for i in range(lo,63))
assert terms(d[0],R1,1)+pars(R1)<B('.00031')
assert terms(d[2],R1)+pars(R1)<2
assert terms(d[0],4*r,1)<B('.002')
tail=B('.207')*(R1/B('.007'))**63/(1-R1/B('.007'))
for row in chart:
    assert sum(terms(v,R1,1)*B('.024')**i for i,v in enumerate(row))+tail<B('.02')*R1
assert B('1e6')*pars(R1)/(B('.001')-pars(R1))<B('1e-88')
# Scalar large-time root and the maximum of the inverse exponential factor.
z=(M+32)*R1/(1-R1)
u=z/2
assert z<2*B.pi() and -z.sin()>B('.82')
assert 3+2*(B(M).log()-(1-B(32)/J).log()+u-(u.sin()/u).log())<B('31.70')
p=(J+32)*R1/(1-R1)
base=p/(J-32)/(1-(-p).exp())
assert base<B('.0236')**2
assert p/(J-32)/B('.82')<B('.0236')**2
assert z/(M-32)/B('.82')<B('.0176')**2
assert 1-(-z).exp()>B('.82')
assert 2*B('.0236')**2<B('.0012')
print('PASS scalar root',z.str(7),base.sqrt().str(8))
# Charge the enlarged radius at J and the moving radius rJ/j separately.
for pair in [True,False]:
    w=B('.0237') if pair else B('1.187')/B(J).sqrt()
    u=R1 if pair else r
    sigden=1-2*u/(1-u)
    d0=1-B('4.1')/J
    assert (1+2*B('2.02')/(J-B('2.02')))/sigden<B('1.0022')
    assert B('1.0022')*(B('1.0022')*u/(1-u)).exp()<B('1.003')
    assert 2/(1-B('2.02')/J)/sigden*(B('1.0022')*u/(1-u)).exp()<B('2.01')
    assert (w*w+u/(1-u))*B('1.003')<B('2.02')/J
    assert (w*w+u/(1-u))*B('2.01')<B('4.1')/J
    assert w/(1-B('2.02')/J).sqrt()<B('.024')
    assert (B('1.003')+4*w*w)/(1-u)/d0<B('1.02')
    assert 4*w*w*B('2.02')*J/(1-B('2.02')/J)/d0<12
    assert B('1.1')*(28*u+B('.04')/J)<B('.01')
    assert 1+B('2.4')*w*w<B('1.002')
    alpha=B('.00031') if pair else B('1.24')*u
    f1=(B('41.4')*B('1.002')+B('4.4'))*alpha**2/(2*(B('.05')-alpha))
    f2=B('22.5')*B('1.002')*(B('.02')*u+B('.001')/J)+B('4.6')*(B('.052')*u+B('.001')/J)+B('1.4')*(B('.013')*u+B('.0001')/J)
    fee=(B('.48')*alpha+B('1.1')*(f1+f2))/B('.99')
    assert fee<B('1.75')*u+B('.05')/J
    A=1+B('2.4')*w*w+B('1.75')*u+B('.05')/J
    if pair:G=A**(M-J)
    else:assert J*(A-1)<5
    print('PASS rate transfer',pair,((A-1)*J).str(8))
assert G<B('1e16')
ret=3*G*(B('.6')*(B('.0176')/B('.026'))**642+2*(M-J)*200000*(B('.024')/B('.038'))**642)
assert ret<B('1e-82')
cmp=3*(ret+B('.22')*(B('.0236')/B('.04'))**270+tail)
assert cmp<B('1e-62')
print('PASS transfer product and terminal price',G.str(7),cmp.str(7))
# The raw residual at 4r, using the same actual midpoints as larger119.py.
buf=inp('jets118.gz','c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb',True)
assert [v[0] for v in buf]==list(range(J,-1,-1))
ctx.prec=340
def held(x):
    assert len(x)==63
    return sum(abs(B(t).mid())*2**(8*i) for i,t in enumerate(x))
assert all(held(x)<B('1.01') for v in buf[:-1] for x in v[1:3])
assert held(buf[-1][1])<2
assert 3*2*6*B('3.2').exp()<3000
assert 2*6*B('3.2').exp()<1000
# Reference map on R and exact map on R1.
x=R1/R
v=x**230/(1-x)
assert L*(B('1e-76')+v*10**9/B('.001')+B('1e-60')/B('.001')+16*B('1e9')*B('1e-36')/B('.001')**2)<B('1e-9')
assert B('.501')*L*(v+B('1e-9')/(1-B('1e-9')))<8
rawtail=3000*(B('3.5e-48')*3000*x**230+1000*(x/2)**230/(1-x/2))
assert rawtail<B('1e-96')
dO=9*B('2e-68')*g**229+B('1e-96')+B('1e-88')
dJ=B('4e-66')*g**229+10*v+B('1e-62')
dF=B('4e-66')*g**229+10**6*v+B('1e-88')
assert max(dO,dJ,dF)<B('1e-59')
assert B('1.5e10')*max(dO,dJ,dF)<B('1e-37')
P=77000000*dO+88000*dJ+B('4.008')*dF+8*max(dO,dJ,dF)
assert P<B('2.5e-56')
print('PASS extended disk stripped bound',P.str(7))
assert 320-8>256 and 320-33-255>10
assert 2*256*B('1.5e10')/B('.81')<B('1e13')
# Verify smaller terminal argument by the exact sums of Section 621.
z=(B('1.002')*J/4095)/4
h=(z/z.tan()).sqrt()
assert (2-h+z/h)/B('.998').sqrt()<B('1.156')
assert 3+2*(B(M).log()-B('.998').log()+2*z-((2*z).sin()/(2*z)).log())<B('23.539')
assert B(2)/M<B('.002')
# Physical alias, moving cutoff and rectangular noise at the new precision.
for k in range(228,256):
    alias=W(k)*B('1e-55')*a**429/g**(k+429)/(1-(a/g)**429)
    noise=W(k)*B('1.02e-1148')*4/B.pi()/a**k
    cut=price(k,5,'1.156')
    if k>=251:print('physical extension',k,alias.str(7),noise.str(7),cut.str(7))
    assert alias+noise+cut<B('.00018')
    assert alias+10*noise+cut<B('.000455')
print('PASS conditional physical recovery through 256 at 1148 digits')
# Enlarged comparison class, retaining exact lower slots and four larger values.
q=B('.6144')/g
assert ((q+a/g)/(1-q*a/g))**4<B('.158')
assert B('1.02e-1146')*(g/a)**255*5<B('8e-739')
assert B('1.02e-1146')*W(255)/a**255*q**4*5>B('.001528')
assert B('7.5e-56')*W(256)*a**429/g**(256+429)*q**4>B('.004163')
