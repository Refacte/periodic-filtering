"""Fold and mixed-radius checks, after the Rebase119 and foldrow120 site replays."""
from pathlib import Path
import hashlib
from flint import arb as B,ctx
import re
if not __debug__:raise RuntimeError
ctx.prec=260
J=2450
R=B(2)**-11
r=R/2
h=lambda x:x/(1-x)
assert hashlib.sha256(Path('gauge117.log').read_bytes()).hexdigest()=="4b31cbd8103af8c3252e2676317c5c886d1910f60298176cb00697f173802c85"
assert 2*(R/B('.05'))**63/(1-R/B('.05'))<B('1e-125')
rate=B('1e-125')
assert 2*3000*10**5*rate/(B('.001')-rate)<B('1e-110')
assert 10**4*rate/(B('1e-7')-rate)<B('1e-110')
assert B('1.934')<2
# Time at the two distinct radii. The signed kernel norm is exact at a positive radius.
for a,k in [(r,B('1.162')),(2*R,B('1.72'))]:
    z=B('1.01')*J*h(a);t=z/2;u=z/4
    assert t<B('1.21')
    assert 3+2*(B(J).log()-B('.99').log()+t-(2-t.sinh()/t).log())<J*B('.01')
    c=(u/u.tan()).sqrt()
    assert (2-c+u/c)/B('.99').sqrt()<k
    assert 2*k*k/J<B('.003')
assert B('1.72')/B(J).sqrt()<B('.035')
print('PASS two time disks and omitted rate')
# Uniform upper bound at site j in the smaller norm.
b=B('.03995')
d=B('.002')
D=(1-2*(1-d).log())/(1-2*h(r))
assert b/(1-d).sqrt()<B('.04')
assert (b*b+h(r))*D*(h(r)*D).exp()<d
assert (b*b+h(r))*2/(1-d)/(1-2*h(r))*(h(r)*D).exp()<B('.004')
assert B('.207')/(1-r/B('.007'))<B('.22')
assert B('1.44').exp()<5
assert (1+B('.03'))*5*(1+B('3.02'))*B('1.06')**2<100
assert 1/(1-B('1.162')/B(J).sqrt()/b)<3
assert 2*3*100<20*50 and 91-50-33>B(91)*50/J
W=20*J*(B('1.162')/(b*B(J).sqrt()))**642
assert 3*2**229*W<B('7.41e-75')
print('PASS tightened infinite error after norm change', (3*2**229*W).str(7))
# Checks at the actual solution.
assert 2*(B('1.15e-43')+B('3e-80'))/(1-B('.001'))<B('2.4e-43')
d=B('3.21e-41'); dy=B('2.4e-43')
line=next(s for s in Path('foldrow120.log').read_text(encoding='utf-8-sig').splitlines() if s.startswith('signed intercept'))
mxb,adj=map(B,re.findall(r'\[[^\]]+\]',line))
assert mxb<B('3.4e-48') and adj<153000
V=B('4.25e-43')
assert B('3.4e-48')+B('.09')*dy+B('4e-43')<V
assert 4*B('3.2').exp()*8<800
assert 3000*800*9<3*10**7
A=3*10**7*V**2+B('1e-110')
assert B('2.8')+1+2+B('.01')<6
assert (B('.06')+B('2.1')*B('.01'))/B('.99')<B('.09')
assert B('3.3').exp()<28
assert B('1e4')/B('.01')**2/(1-(3*V+d)/B('.01'))<B('2e8')
A0=B('2e8')*(3*V+d)**2+B('1e-110')
# Cost of changing the position in the omitted spatial terms.
assert B('.02660')+B('.058')*B('2e-5')<B('.02661')
assert B('3.58e-49')*dy/(B('1e-5')-dy)<B('1e-86')
assert B('.191')*(R/B('.009'))**63/(1-R/B('.009'))<B('1e-80')
Elocal=3*(B('7.41e-75')+B('1e-80')+B('1e-76')+5*dy**2+B('1e-86'))
assert Elocal<B('2.26e-74')
Eouter=3*B('.207')/(1-2*R/B('.007'))*(B('.035')/B('.040'))**270
proj=Eouter*153000/2**228
assert proj<B('6e-80')
err=77000000*A+B('.501')*8*A0+88000*Elocal+proj
print('PASS projected two-slot error',err.str(9))
assert B('7.2e602')*err+10**440+40<B('2e534')
assert B('1.28e605')*err+10**440+40<B('4e536')
print('PASS two stationary bounds')
