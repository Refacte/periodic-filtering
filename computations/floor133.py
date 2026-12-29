"""Fixed-prefix adverse sign pair in the recorded disk model alone."""
from pathlib import Path
from flint import arb as B, acb as C, ctx
from math import factorial
import gzip,json,hashlib
from evidence133 import verify,price
assert __debug__
data=verify(Path('circle133'))
assert list(data)==list(range(215))
N=429
k=323
def conv(q):
    return B(q.numerator)/q.denominator
raw=gzip.decompress(Path('jets118.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
low=json.loads(raw)[-1]
del raw
assert low[0]==0 and len(low[1])==63
ctx.prec=340
co=[B(q).mid()*2**(18*i) for i,q in enumerate(low[1])]
ctx.dps=1850
rho=B('5900000e-12')
a=4096*rho
t=[]
for i,row in data.items():
    z=rho*C(2*B(i)/N).exp_pi_i()
    val=co[-1]
    for h in reversed(co[:-1]):val=z*val+h
    y=C(*(conv(x) for x in row[-1]))
    assert y.is_exact()
    t.append(-(1-z).log()/(2*z)*(y-val))
hat=C.dft(t+[x.conjugate() for x in t[:0:-1]])
assert len(hat)==N and all(h.imag.contains(0) for h in hat)
ctx.dps=110
g=list(map(B,['1.67','1.22','.977']))
U=list(map(B,['1.4e-45','2e-148','2e-240']))
cap=sum(abs(h)*(g[0]/a)**l/N for l,h in enumerate(hat))
print('absolute coefficient sum at 1.67',cap.str(10))
assert cap<U[0]

e=min(conv(price(row)) for row in data.values())
assert cap+e*(g[0]/a)**k<U[0]
f=(2*B.pi()**2/rho)**k/(factorial(k-3)*226*227*B('4503063780.4878928094','1e-8'))
n=k+1
lo=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
hi=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
hold=sum(z/(2*(k-j+1)) for j,z in enumerate(co))
origin=f*((-1)**k*(hat[k].real/N+rho**k*hold)+rho**k*lo.union(hi))
print('base, attainable motion',origin.str(10),(f*e).str(10))
assert abs(origin)<100 and f*e>1000
print('PASS opposite signs at 324 in the new three-disk comparison, prefix fixed through 322')
