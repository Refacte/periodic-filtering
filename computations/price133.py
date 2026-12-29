"""Prefix-constrained coefficient recovery in the recorded three-disk class.
The trial multipliers are rational. No numerical optimization is needed to verify them.
Run with python -B price133.py in the supplement root."""
from pathlib import Path
from flint import arb as B, acb as C, ctx
from math import factorial
import gzip,json,hashlib
from evidence132 import verify,price
assert __debug__
data=verify(Path('circle132'))
assert list(data)==list(range(215))
N=429
k=308
def conv(q):
    return B(q.numerator)/q.denominator
raw=gzip.decompress(Path('jets118.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
low=json.loads(raw)[-1]
del raw
assert low[0]==0 and len(low[1])==63
ctx.prec=340
co=[B(q).mid()*2**(18*i) for i,q in enumerate(low[1])]
ctx.dps=1650
rho=B('6381510e-12')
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
g=list(map(B,['1.62','1.22','.977']))
U=list(map(B,['1e-45','8e-133','9e-220']))
cap=sum(abs(h)*(g[0]/a)**l/N for l,h in enumerate(hat))
print('absolute coefficient sum at 1.62',cap.str(10))
assert cap<U[0]
scale=B(10)**1355
E=[scale*conv(price(row)) for i,row in data.items()]
E=E+E[:0:-1]
av=sum(E)/N
assert len(E)==N and min(E)>1
v=[C(2*B(i)/N).exp_pi_i() for i in range(N)]
L=list(map(B,['-.0093016302440653','-.0300090876742439','-.0247451540670947']))
def H(z):return 1+z*(L[0]+z*(L[1]+z*L[2]))
assert sum(abs(x) for x in L)<1
def tail(m):
    t=a/g[m]
    s=sum((l*t**(k+N-j))**2 for j,l in enumerate([B(1)]+L))
    return scale*U[m]*(s/(1-t**(2*N))).sqrt()
linear=sum(e*abs(H(z)) for z,e in zip(v,E))/N
allowance=sum(tail(m) for m in range(3))
ub=(linear+allowance)/av
print('upper, alias cost, relative',linear.str(12),allowance.str(12),ub.str(13))
assert ub<B('.99959754')
# x_i=e_i conjugate(H_i)/abs(H_i). The target is the real zero mode.
x=[e*H(z).conjugate()/abs(H(z)) for z,e in zip(v,E)]
d=[h/N for h in C.dft(x)]
assert len(d)==N and all(h.imag.contains(0) for h in d)
for j in (0,N-5,N-4,N-3,N-2,N-1):
    w=sum((z.conjugate()**j)*y for y,z in zip(x,v))/N
    assert w.overlaps(d[j]) and abs(w-d[j])<B('1e-80')
b=[h.real*(g[1]/a)**(k+j)/(scale*U[1]) for j,h in enumerate(d)]
rest=sum(map(abs,b[:424]))
rx=rest+abs(b[426])+sum(abs(b[426-j]+b[426+j]) for j in (1,2))
iy=rest+sum(abs(b[426-j]-b[426+j]) for j in (1,2))
print('remaining, real, imaginary, sum of squares',rest.str(10),rx.str(10),iy.str(10),(rx*rx+iy*iy).str(11))
assert rx<B('.99959') and iy<B('.022') and B('.99959')**2+B('.022')**2<1
lb=d[0].real/av
print('lower ratio',lb.str(13))
assert lb>B('.99959747')
f=(2*B.pi()**2/rho)**k/(factorial(k-3)*226*227*B('4503063780.4878928094','1e-8'))
print('X309 measurement radius, realized displacement, upper',(f*av/scale).str(12),(f*lb*av/scale).str(12),(f*ub*av/scale).str(12))
assert f*lb*av/scale>B('1908.29') and f*ub*av/scale<B('1908.31')
print('PASS prefix through 307, slot 308. Only the recorded disk class.')
