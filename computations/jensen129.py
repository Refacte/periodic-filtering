"""Finite exact checks of translation, real intervals and root separation.
The all-orders theorem is analytic. Tests include repeated zeros and signed lists."""
from math import factorial as fact
from fractions import Fraction as Q
from flint import fmpz_poly as Poly,arb as B,ctx
import random
assert __debug__
ctx.dps=165
X=Poly([0,1])
def jensen(a,n):
    p=X**n
    for u in a:p+=p.derivative()*u
    return p
def roots(p):
    # Root reality follows from the proved matrix identity. Check isolating disks too.
    z=p.complex_roots()
    assert all(t.imag.contains(0) for t,k in z)
    v=sorted((t.real for t,k in z for _ in range(k)),key=lambda t:float(t))
    assert len(v)==p.degree()
    return v
def moment(a,n):
    # n! times e^(xz) times the regularized product through order n.
    # No first moment used by this construction.
    f=[Poly([1])]
    S=[0,0]+[sum(w**j for w in a) for j in range(2,n+1)]
    for k in range(1,n+1):
        f.append(X*f[-1]+sum(((-1)**(j+1)*S[j]*fact(k-1)//fact(k-j))*f[k-j] for j in range(2,k+1)))
    return f[n]
L=0;M=0
rng=random.Random(20261228)
for n in range(3,18):
    for a in ([0]*n,[1]*n,[-2]*n,[1,-1]*(n//2),[7]+[0]*n,[10**9,-10**9,1,-2],
              [rng.randrange(-11,12) for _ in range(2*n)],
              [(-3)**i for i in reversed(range(n+1))]):
        p=jensen(a,n);f=moment(a,n)
        assert f==p(X-sum(a))
        short=jensen(a[:n-2],n)
        y=roots(short);v=roots(f)
        assert sum(bool(t==0) for t in y)>=2
        for u,t in zip(y,y[1:]):
            if t==0 and u==0:continue
            assert t-u>0 and 4*n**4*(t-u)>max(abs(u),abs(t))
            M+=1
        rad=n*sum(abs(x) for x in a[n-2:])
        if rad:
            # Allow an infinitesimal slack only in this floating enclosure test.
            assert all(abs(x-sum(a)-z)<B(rad)+B('1e-50') for x,z in zip(v,y))
        best=min((d.upper() for d in [x-z for z,x in zip(v,v[1:])]))
        for x,z in zip(v,v[1:]):
            if (z-x).lower()>best:continue
            if rad==0:assert x==z==sum(a)
            else:assert abs((x+z)/2-sum(a))<20*n**4*rad
        L+=1
    for m in range(1,n-1):
        for l in [n,n-1]:
            q=jensen([1]*l,m)
            assert X*q.derivative().derivative()+(X+(l-m+1))*q.derivative()==m*q
            assert q[1]*(l-m+1)==q[0]*m
    for i in range(n+2):
        j=n+1-i
        assert i*(i+1)+2*n*j==(n+1)*(n+2)+j*(j-3)
print('PASS shifted polynomials, sign and ties',L,'distinct gap checks',M)
print('PASS base ODE, reciprocal sum and weighted Taylor exponents')
