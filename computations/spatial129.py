"""Majorant with larger last spatial disk, no dependence on observed signs."""
import wide118 as w
from pathlib import Path
from hashlib import sha256
from flint import arb as B,ctx
assert __debug__ and sha256(Path("wide118.py").read_bytes()).hexdigest()=="89c162875c70a713d9c820be32cf7b71a20a20b73ef24d9a7a2e1df6961b22bc"
w.inputs()
a=w.seed()
d=w.chart('.003','.0268',2001,w.low(a,'.003'))
assert d<B('.139')
print('PASS .003 mesh .0268 spatial degree 2001',d.str(10))
J,M,K=2450,21000,272
b=B('.02678');mu=B('.001');x=B(J)/4096/M
h=x/(1-x);D=(1-2*(1-mu).log())/(1-2*h)
assert (b*b+h)*D*(D*h).exp()<mu
assert (b*b+h)*2*(D*h).exp()/(1-mu)/(1-2*h)<B('.002')
assert b/(1-mu).sqrt()<B('.0268')
assert d/(1-x/B('.003'))<B('.15')
assert B('1.155')/(b*B(M).sqrt())<B('.30')
assert 1000-K-33==695 and 695*(M-600)>600*M
assert 320-K-33==15 and 15*(J-10)>10*J
assert K+1<312 and 2*(K+1)*B('1.5e10')/B('.81')<B('1.02e13')
assert 2*100/(1-B('.30'))<1200
# A new independent disk for the spatial residual only. The actual state
# comparison region stays the same as before.
print('PASS moving remote disk and forcing estimates through slot',K)
