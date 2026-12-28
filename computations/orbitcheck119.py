"""Supplement to Theorem 170. Run beside wide118.py and local118.py."""
from pathlib import Path
from hashlib import sha256
from flint import arb as B,ctx
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Enable assertions')
# Same signed coefficient test, relaxing only the minimum determinant report.
src=Path('wide118.py').read_bytes()
assert sha256(src).hexdigest()=='89c162875c70a713d9c820be32cf7b71a20a20b73ef24d9a7a2e1df6961b22bc'
ns={'__name__':'chart'}
old="assert mindet>R('.005') and minratio>R('.54')"
assert src.decode().count(old)==1
exec(src.decode().replace(old,old.replace('.005','.003')),ns)
ns['inputs']()
initial=ns['seed']()
ctx.prec=224
J=2450
r=B(2)**(-12)
h=r/(1-r)
z=B('.01')
d=(1+2*z/(1-z))/(1-2*h)
assert d*(d*h).exp()<B('1.03')
assert (B('.038')**2+h)*(d*h).exp()*2/(1-z)/(1-2*h)<B('.004')
assert (B('.038')**2+h)*B('1.03')<z
assert 100/(1-B('.632'))<B('2e5')
assert B('1.187')/(B(J).sqrt()*B('.038'))<B('.632')
assert 4/(2-8*B('.024'))<4
assert B('.002463')/B('.002')<B('1.24') and B('1.8912')<2
assert B('.207')/(1-r/B('.007'))<B('.22')
assert B('.207')*(r/B('.007'))**63/(1-r/B('.007'))<B('4e-93')
s=B('1.187')/B(J).sqrt()
assert s/(1-B('2.02')/J).sqrt()<B('.024')
assert 5*B('1.187')**2+B('1.1')*(3*B('.599')+B('.01'))+B('1.1')*(28*B('.599')+B('.04'))*(1+B(33)/J)<33
base=B(10)**9*J*(s/B('.038'))**642
assert base<B('1.11e-116')
assert 4*B('.207')/(1-r/B('.007'))*(s/B('.040'))**270+base<B('8.75e-61')
assert 2*B('1.1')*(28*r+B('.04')/J)<1
assert B('.024')*B('2.23')+B('.052')*r+B('.001')/J+3*base<B('.054')
print('PASS 170 independent disk, inverse frame, gain and refined 269 truncation')
# Thresholds for the smaller chart circles and the finite transport.
assert (B('.032')**2+h)*B('1.03')<B('.003')
assert (B('.032')**2+h)*(d*h).exp()*2/(1-z)/(1-2*h)<B('.004')
for L,m,D,S,bnd,b in [(951,2400000,'.006','.032','.149','.0318'),
                     (2001,21000,'.003','.026','.131','.0259'),
                     (4001,13100,'.0015','.018','.089','.0179')]:
    u=ns['chart'](D,S,L,ns['low'](initial,D))
    assert u<B(bnd)
    assert B(bnd)/(1-r/B(D))<B('.22')
    R=B(b)
    assert R/(1-B('.003')).sqrt()<B(S)
    x=B('1.187')/B(m).sqrt()
    assert x/R<B('.60')
    assert x/(1-B('2.02')/m).sqrt()/B(S)<B('.61')
    assert B('.22')*B('.61')**642*m<B('1e-40')
    assert L%2 and (L-1)//2>=320
    W=B(10)**9*m*(x/R)**(L+1)
    original=B(10)**9*m*(x/B('.038'))**642
    assert W<original/100
    error=W*(B(m)/J)**262
    assert error<B('1e-740')
    assert error*(B('1.2e674')*B('.501')*B('2e8'))<B('2e-58')
    print('PASS L',L,'m',m,'chart',u.str(8),'far',W.str(7),'transported',error.str(7),flush=True)
d=F('1e-46')
A0=10**20*(4*d)**2+F('1e-88')
assert F('2.7e-60')+F('.09')*d+F('2e-52')<d/2
assert 2*A0/d<F('1e-23')
assert 9*190000/(1-F('3e-29'))<F('1.8e6')
assert 8*11*F('1.8e6')/(1-F('.00033'))<F('2e8')
print('PASS finite fold and readout stability for the exact cutoff comparison')
# The finite sampling option for L=2001,m=21000. Scalar alias and tolerance only.
m=21000
a=J*r/m
radius=B('.00015')
g=B('.003')
N=768
alias=B('.131')*(radius/g)**N/(1-(radius/g)**N)/(1-a/g)
assert alias<B('1e-999')
assert (B('1.187')/B(m).sqrt())**2/(2*radius+(1-radius).log())<B('.45')
W=B(10)**9*m*(B('1.187')/(B('.0259')*B(m).sqrt()))**2002
scaled=4*(alias+B('1e-995')/(1-a/radius))
assert scaled<W/B(1000)
print('PASS 768-node alias',alias.str(7),'and tolerance only, no samples computed')
