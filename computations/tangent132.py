"""The first residual derivative at zero mesh, including the true state tube."""
import json,gzip
from pathlib import Path
from hashlib import sha256
from flint import arb as B, ctx
from prefix114 import mm,inv,curr,delayed,final
from chain117 import unpack
import prefix114,fold105
prefix114.calc=fold105.calc
assert __debug__
def checked(d,h):
    assert sha256(d).hexdigest()==h
    return d
buf=json.loads(checked(gzip.decompress(Path("jets118.gz").read_bytes()),"c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb"))
d,_=unpack(checked(Path("chain117.json").read_bytes(),"6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8"))
J=2450
ctx.prec=340
assert [v[0] for v in buf]==list(range(J,-1,-1))
x=[tuple(B(z[0]).mid()+B(0,'3e-46') for z in v[1:3]) for v in reversed(buf)]
a=d[0][0]
c=a.tanh()
r=(-4*a).exp()
assert B('.95')<a<B('.958') and B('.74')<c<B('.75')
assert B('1.8')<x[0][0]<B('1.9') and B('.88')<x[0][1]<B('.881')
P=(B(1),B(1),c,c-2*a)
Pinv=inv(P)
def row(u,A):return (u[0]*A[0]+u[1]*A[2],u[0]*A[1]+u[1]*A[3])
(G,F),D=delayed(x[1],a,c,r)
_,(g1,g2,t1,t2)=final(G,F,x[0][1],a,c)
u=row((g1,B(-1)),mm(D,P))
for j in range(1,J):
    _,C=curr(x[j],a,c)
    _,D=delayed(x[j+1],a,c,r)
    assert C[0]*C[3]-C[1]*C[2]<0
    U=mm(mm(Pinv,inv(C)),mm((-D[0],-D[1],D[2],D[3]),P))
    u=row(u,U)
print('true first residual row in exact constant frame',u[0].str(12),u[1].str(12))
assert B('14770')<u[0]<B('14771') and B('-144')<u[1]<B('-143')
src=checked(Path("infinity100.py").read_bytes(),"2f478a91eb94e164edcf7572a67b6fb41d372075e0925862b1fb97377669d621")
ns={}
exec(src.decode("utf-8-sig").split("print('PASS transformed")[0],ns)
assert ns["a"].overlaps(a)
M=mm(Pinv,ns["P1"])
assert abs(M[0])<B('.148') and abs(M[1])<B('.502') and abs(M[2])+abs(M[3])<B('1e-90')
assert B('1.3456')<1/c<B('1.347')
s=B('.0205')
assert 1/B(J).sqrt()<s
lo=14770*(B('1.3456')-s*B('.148'))
hi=144+14771*s*B('.502')
assert lo>B('19829') and hi/lo<B('.016') and B('3.938')*lo>78000
print('PASS true moving row |a_J| > 78000 and |b_J / a_J| < .016')
e=B('3e-17')*(B(36)/J)**20
iv=B('1.1')*B('22.5')*e
assert iv<B('1e-9') and B('1.1')*(B('4.6')+B('22.5')*B('1.002'))/(1-iv)<31
assert 31*e*(B('1.02')*J)**3<1
eps=1/B(J)**3
den=1-eps-B('.016')*(B('.0035')+eps)
assert den>B('.99994')
assert (B('.722')/J+eps+B('.016')*(B('.023')+eps))/den<B('.00067')
print('PASS critical transfer error and forward cone')
