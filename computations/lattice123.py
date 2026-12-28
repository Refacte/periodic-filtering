"""Consistency check against the last proposed position lattice. This cannot replace a path proof."""
from third123 import data,decimal_box,Q,D
from flint import arb as B,acb as C,ctx
from pathlib import Path
if not __debug__:raise RuntimeError
def exact(x):return B(x.numerator)/x.denominator
pts,Y=data()
ctx.dps=1176
p=ctx.prec
ctx.dps=1300
rho=B(6381510)/10**12
assert p>=3900
def lattice(x):
    if x.is_zero():return B(0),B(0)
    k=int((abs(x).log()/B(2).log()).floor().unique_fmpz())+1
    h=B(2)**(k-p)
    j=((x/h)+B('.5')).floor().unique_fmpz()
    assert j is not None
    return abs(x-j*h)/h,j*h
def decode(z,h,y,pt):
    v=y+2*z*C(*pt)/h
    dx,a=lattice(v.real)
    dy,b=lattice(v.imag)
    return dx.max(dy),C(a,b)
maxer=B(0)
for i,(u,v) in enumerate(pts[:215]):
    z=rho*C(0,2*B.pi()*i/429).exp()
    h=-(1-z).log()
    y=C(0)
    for c in reversed(Y):y=exact(c)+z*y
    s,t=decode(z,h,y,[B(u)/D,B(v)/D])
    maxer=maxer.max(s)
    if i in [0,53,107,214]:
        f=Path(f'narrow122/node-{i}.log')
        a=[decimal_box(l.split(' ',3)[-1])[0] for l in f.read_text().splitlines() if l.startswith('sample')]
        w,k=decode(z,h,y,[exact(x) for x in a])
        assert k==t and w<B('1e-20')
        print('narrow',i,w.str(4),k==t)
assert p==3910 and maxer<B('4e-16')
print(p,maxer.str(6))