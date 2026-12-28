"""Stationary response on strips of four. Run from the edition root with assertions on."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod, comb
from pathlib import Path
import contextlib, io
from flint import arb as B, ctx
assert __debug__

# The complex-ball constants refer to the existing full 230-slot transfer.
d,V,rho,E=map(Q,('3e-36','3e-37','2e-52','1e-57'))
assert Q('9e-58')+3*(Q('4e-93')+Q('1e-76')+5*d*d)<E
A1=10**9*V**2+Q('1e-88')
A0=10**20*(3*V+d)**2+Q('1e-88')
assert 3*V+d<Q('1e-8') and 190000*E+130000000*A1<rho
assert Q('.09')*d+Q('2.7e-60')+rho<V
assert 130000000*(2*10**9*V+Q('1e-80'))<Q('8e-20')
M=8*(Q('14e-80')+10*rho+A0)
gain=2*M/d
assert Q('1.61e-50')<d/2 and M<Q('2.82e-50') and gain<Q('1.88e-14')
err=Q('8e-14')
assert Q('.501')*8*gain/(1-gain)<err
print('PASS physical inverse slope error below 8e-14 in the finite algebra')

# Extract just the first four entries of the affine multiplier. Initial proposal
# data, order and precision of arithmetic agree with the full transfer. The
# terminal time proposal is the only inexact nonlinear input computed on the fly.
# Even if its rounded coefficients differ, the proof uses its checked residual.
src=Path('transwide118.py').read_bytes()
assert sha256(src).hexdigest()=='9b2f3c2c468cac7b8f4748eb987e5cde09fd8a3adab95711f5f9249a81e4920d'
src=src.decode().replace('K,J=229','K,J=3')
assert src.count('K,J=3,2450')==1
src=src[:src.index('    row=tuple')]+'''    return [-(I0[0]*he/2)[j]*(-4096)**j for j in range(K+1)]
'''
ns={}
exec(compile(src,'reduced_transfer132','exec'),ns)
with contextlib.redirect_stdout(io.StringIO()):
    aff=ns['main']('jets118.gz',12)
def ball(v):return B(v.numerator)/v.denominator
lo=list(map(Q,('3.93820138182','2.47799378','16.04880','38.43')))
hi=list(map(Q,('3.938201381821','2.47799379','16.04882','38.45')))
H=[]
for j in range(4):
    u=aff[j]+B(0,ball(err)*4096**j)
    assert ball(lo[j])<u<ball(hi[j])
    H.append(u)
    print('positive multiplier',j,'inside',lo[j],hi[j])
L=sum(h*Q(20,272)**j*(1+Q(j,275)) for j,h in enumerate(hi))
assert L<Q('4.24') and Q('4.24')**2/36<Q(4095,8192)
print('PASS weighted strip gain below 4.24 and sufficient squared input budget 1/36')

# Mechanical test of the exact signed filter on strongly mixed real inputs.
def r(k): return Q(k-21,k+3)
def gamma(K,i): return r(K+3)*(K+2)*(K+1)/((i-1)*(i-2))
def weight(k,j):return Q(20**j,prod(range(k-j,k)))
from itertools import product
for K in (272,544,10**8):
    for row in product((-9,0,4),repeat=4):
        x=dict(enumerate(row,K))
        t={}
        for k in range(K,K+4):
            t[k]=sum(hi[j]*weight(k,j)*x[k-j] for j in range(k-K+1))
            s=t[k]-r(k)*t.get(k-2,0)
            proxy=Q(0)
            for i in range(K,k+1):
                beta=max(0,gamma(K,i)*max(0,x.get(i-2,0))-x[i])
                proxy+=hi[k-i]*weight(k,k-i)*beta
            assert max(0,-s)<=proxy
print('PASS mixed-sign four-slot filter tests')

# Recover the actual first-residual entries by triangular inversion on the
# measured head. This part uses the interval hypotheses of Theorem 323.
with contextlib.redirect_stdout(io.StringIO()):
    import read131 as rd
ctx.dps=100
A=2*B.pi()**2
least=B(100)
for K in range(252,278,4):
    p={K-2:rd.z[K-2],K-1:rd.z[K-1]}
    x={}
    for i in range(K,min(K+4,278)):
        p[i]=ball(r(i))*p[i-2]
        c=1+(2*rd.cut.K/rd.cut.b if i%2==1 else 0)
        f=c*(rd.z[i]-p[i])
        x[i]=(f-sum(H[j]*A**j/prod(range(i-j,i))*x[i-j] for j in range(1,i-K+1)))/H[0]
        diff=x[i]-ball(gamma(K,i))*x.get(i-2,0)
        assert x[i]>0 and diff>B('.15')
        least=min(least,diff.lower())
assert least>B('.15')
print('PASS physical residual margins above .15 at 252 through 277 including a partial strip')

# Feedback through k=529 using even the two inconclusive intervals for y.
assert all(abs(rd.y[i])<B(2)/3 for i in range(250,278))
assert abs(rd.y[278])<563 and abs(rd.y[279])<6270000
assert 0<rd.cut.b<4510000000
D=Q(4510000000,comb(498,249))
for k in range(500,530):
    bound=Q(0)
    for j in range(k-499):
        m=k-j
        V=Q(2,3) if m<=527 else 563 if m==528 else 6270000
        bound+=V**2*D*Q(m-499,m-1)*Q(500,m)**249*(3*10**21)*Q((4096*20)**j,prod(range(m,k)))
    assert bound<(Q('9e-75') if k<=521 else Q('1.3e-61') if k<=527 else Q('3.1e-57'))
print('PASS reserve feedback through 521, 527, 529 below 9e-75, 1.3e-61, 3.1e-57 respectively')
