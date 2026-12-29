"""Two polynomials in a synthetic information class. No stationary trajectory is launched.
No equality between stationary outputs at different terminal degrees is assumed.
Run with python -B ambiguity135.py at the supplement root.
"""
from math import factorial
from pathlib import Path
from flint import arb as B, acb as C, acb_mat, ctx
import gzip,json,hashlib
from package543 import audit
from docket134 import read, stats, sha
from evidence133 import verify, price as old_price
assert __debug__

for folder,digest in [('circle134','8bd7e88b6c86da35d6ca37caaa45c330a1eb326773f5378d6dd92be5ed294738'),
                      ('circle133','dc386cbc568a4c227c40824bc068257ce44fc4fe0007fe9a189866c8f9e04d87'),
                      ('block134','365492077c469326b8e44d6b71e6cdee1d580985636999ad7bd21f8d0083e26a')]:
    assert sha(Path(folder)/'runs.jsonl')==digest
samples=read(Path('circle134'),489,2351)
high=audit(Path('block134'))
older=verify(Path('circle133'),mutate=False)
assert set(high)=={0,1,93,186,279,371,372}
raw=gzip.decompress(Path('jets118.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
low=json.loads(raw)[-1]
assert low[0]==0 and len(low[1])==63
ctx.prec=340
co=[B(q).mid()*2**(18*j) for j,q in enumerate(low[1])]
assert all(q.is_exact() for q in co)
ctx.prec=6400
rho=B(59)/10**7
def root(i,n):return C(2*B(i)/n).exp_pi_i()
def arb(x):return B(x.numerator)/x.denominator
def ev(c,z):
    t=c[-1]
    for u in reversed(c[:-1]):t=t*z+u
    return t
def strip(i,n,row):
    z=rho*root(i,n)
    p=C(arb(row[0]),arb(row[1]))
    # Higher-precision dyadics at 744 are rounded outward at this step.
    assert p.is_exact() or n==744
    return -(1-z).log()/(2*z)*(p-ev(co,z))
nodes=[strip(i,489,samples[i]) for i in range(245)]
c=C.dft(nodes+[x.conjugate() for x in nodes[:0:-1]])
assert len(c)==489 and all(u.imag.contains(0) for u in c)
c=[u.real/489 for u in c]
R=B("1.67")/(4096*rho)
cap_C=sum(abs(a)*R**j for j,a in enumerate(c))
assert cap_C<B("2.215e-80")
# Compose the degree-488 interpolant at the 429 roots by reducing modulo x^429-1.
e429=C.dft([sum(c[j::429]) for j in range(429)])
d429=max(abs(strip(i,429,v[-1])-e429[i].conjugate())/arb(old_price(v)) for i,v in older.items())
min429=arb(min(map(old_price,older.values())))
assert d429<B(".020") and min429>B("2.59e-1425")
print('429 relative discrepancy',d429.str(10),'min price',min429.str(10))
gaps={}
for i,row in high.items():
    z=root(i,744)
    gap=(strip(i,744,row)-ev(c,z))*10**1615
    gaps[i]=gap
    if i not in [0,372]:gaps[744-i]=gap.conjugate()
    else:assert gap.imag.contains(0)
    assert abs(gap)<B('.067')
    print('744 index',i,'scaled discrepancy',abs(gap).str(9))
assert set(gaps)==set(range(0,744,93))|{1,743,371,373}
A=2*B.pi()**2
b=B('4503063780.4878928094','1e-8')
W=A**370/(b*factorial(369))
ampl=W/rho**370
base=ampl*(c[370]+rho**370*sum(co[j]/(2*(371-j)) for j in range(len(co))))
bill=ampl*arb(stats(samples,489)[0])
gauge=W*B('.15444')/(371*B(371).sqrt()*B('.20289')**371)
ctx.prec=180
assert B('6.74201689')<base<B('6.74201690') and gauge<B('2e-67')
assert B('27.99524683')<bill<B('27.99524684')
print("center after held restoration",base.str(14),"mean charge",bill.str(14),"gauge bound",gauge.str(7))
n=459
u=sorted(gaps)
m=len(u)
# Gram matrix of nonnegative consecutive frequencies. Distinct roots imply exact rank m.
def kernel(i,N,j):
    if i*744==j*N:return C(1)
    y=root(i,N)*root(-j,744)
    assert abs(1-y)>0
    return (1-y**n)/(n*(1-y))
mat=acb_mat(m,m,[kernel(i,744,j) for i in u for j in u])
vec=acb_mat(m,1,[gaps[i]*root(-371*i,744) for i in u])
v=mat.solve(vec)
cost=sum(abs(v[t,0]) for t in range(m))
assert cost<B('.872')
for t,i in enumerate(u):
    assert v[t,0].overlaps(v[u.index((-i)%744),0].conjugate())
    assert sum(mat[t,j]*v[j,0] for j in range(m)).overlaps(vec[t,0])
def charge(i):
    return sum(abs(v[t,0])*abs(kernel(i,489,j)) for t,j in enumerate(u))
slack=min(arb(p[2])*10**1615-charge(i) for i,p in samples.items())
assert slack>B("2.900")
print("correction l1",cost.str(10),"489 min slack",slack.str(10))
s=37
q=B('.88')
d=B('2.30')
motion=d*(2*(1+q**s)/(1+q))**3
assert motion<B('2.844')<slack and (motion+cost)*B('1e-1615')+d429*min429<min429
disk=cap_C+B('1e-1615')*(cost*R**(370+n)+8*d*R**(370+12*s))
assert disk<B('2.216e-80')<B('1.4e-45')
print('unit circle motion bound',motion.str(9),'first disk bound',disk.str(9))
gain=ampl*B('1e-1615')
assert B("5.52694")<gain<B("5.52695")
origin=base+B(0).union(gauge)
left,right=origin-d*gain,origin+d*gain
assert left<B("-5.96") and right>B("19.45")
print("gain",gain.str(11),"G370 endpoints with gauge",left.str(11),right.str(11))
print("PASS disk model only, fixed prefix through 369, both complete grids and 12 exact comparison values")
