"""Exact weight constants and an independent low-order check of the critical transfer.
Run from the directory containing the paper, Python 3.12 and python-flint 0.9.0.
The branch identification, the defect estimates and Cauchy's formula are paper inputs.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from flint import arb as B, arb_series as S, ctx
assert __debug__
for name,digest in [('profiles99','e778b6a0b3e9ca8c374395339192449b110fe255f55f33afb7821c10d2d513ea'),
                    ('drift99','9e38afbd396718eafa4dbd4150e0ee56a17fa90cd0f9af518ae19898f6c8aaa6')]:
    assert sha256(Path(name+'.py').read_bytes()).hexdigest()==digest
ns={}
exec(Path('profiles99.py').read_text().split('f,g=solve(210)')[0],ns)
f,g=ns['solve'](10)
a,c,w,r,rho=(ns[k] for k in ('a','chi','W','r','rho'))
ell=1/(2*w).sqrt()
assert B('1.56')<ell<B('1.57') and g[1].overlaps(ell)
assert B('1.88')<rho<B('1.89')
assert B('.95')<a<B('.958') and B('.74')<c<B('.75')
assert B('1.3456')<1/c<B('1.347')
print('PASS independently reduced physical normalization and clock brackets')
# Use raw width and center derivatives, without the analytical row preconditioner.
ctx.cap=9
s=S([0,1]); one=S([1])
D,T=S(f),S(g)
u=one
for j in range(6):
    u=1+s*s*(1+rho*u.log())
X=-s/u.sqrt()
def deriv(w,t,sign):
    e=(a*t).exp()
    C=((a*w).exp()+(-a*w).exp())/2
    Sh=((a*w).exp()-(-a*w).exp())/2
    H=c+2*sign-t
    return e*(a*Sh+H*(a*C-Sh/w)/w),e*(a*(C+H*Sh/w)-Sh/w)
def currents(d,t):
    w=1+d
    return (2+c-t,-w,*deriv(w,t,-1))
def delayed(d,t):
    w=1+d
    b,h=deriv(w,t,1)
    return 2-c+t,w,-r*b,-r*h
def mm(A,B):
    return tuple(A[i]*B[j]+A[i+1]*B[j+2] for i in (0,2) for j in (0,1))
def inv(M):
    p,q,b,t=M
    den=p*t-b*q
    return t/den,-q/den,-b/den,p/den
P0=(one/c,one,one,(c-2*a)*one)
C0=currents(D,T);V0=delayed(D(X),T(X))
T0=mm(inv(mm(C0,P0)),mm(V0,P0))
p0,p1=T0[0][1]/2,T0[1][1]/(1+r)
assert abs(p0/c)<B('.148') and abs(p1/c)<B('.502')
def frame(y):
    return mm(P0,(one+p0*y,p1*y,0*one,one))
Z=mm(inv(mm(C0,frame(s))),mm(V0,frame(X)))
assert all(q.prec>=5 for q in Z)
assert all((z[0]-k).contains(0) for z,k in zip(Z,(1,0,0,r)))
assert Z[0][1].contains(0) and Z[1][1].contains(0) and Z[0][2].contains(B('1.5'))
om=Z[1][2]/(1-r)
th=Z[0][3]+om*Z[2][1]
assert B('.72208658')<om<B('.72208660') and B('1.00855450')<th<B('1.00855453')
assert B('4.59')<Z[0][4]<B('4.91')
print('PASS direct raw Jacobian check, compensator in (1.00855450,1.00855453)')
# Check frame bound and the proposed concentration calculation with rationals.
s0=Q('.0205')
assert (1/(1-s0*(Q('.148')+Q('.502'))))*2<3
assert 2*(1+Q('.016'))*3<8
j0=2454
assert Q('1.02')**3<Q('1.04')**2 and Q('1.04')+Q('.51')/j0<Q('1.56')*Q('.7')
assert Q('1.5')+Q('1.02')*s0+Q('5.55')*s0**2<2
assert 170<j0-8  # (j+2)(j+9)<(j+20)(j-8)
eta=Q('3e-17')*Q(36,j0)**20
assert j0<50**2
assert (j0+8)*Q('.7')*50*j0*eta < Q('2e-45')
assert Q('.49')+Q('2e-45')*10**42 < Q(4095,8192)
assert Q('.49')+(5-Q('.49'))*Q('.002161')<Q(4095,8192)
print('PASS new omitted mass below 2e-45 and secondary energy allowance 1e42')
# 1.002 in the transfer bound follows from the refined first row estimate.
assert 1+(Q('1.526')+Q('.722'))*s0**2<Q('1.001')
assert Q('1.1')*(Q('4.6')+Q('22.5')*Q('1.003'))/(1-Q('1e-9'))<31
assert 31*Q('3e-17')*Q(36,2450)**20*(Q('1.02')*2450)**2<Q('1e-14')
assert Q('1.53')**2*Q('1.02')*2452<77**2
assert Q('.6')*Q('1.001')<Q('3.95')-Q('3.26')
print('PASS critical transfer, cone entrance and ratio margins')
# For synthetic errors of alternating sign the zero offset fails even monotonicity.
for n in (j0,10000,10**6,10**21):
    factor=(1+Q(2,n))*Q(n,n+1)**20
    assert (n+9)*factor < n-8
    e=Q(36,n)**20
    old=1+e
    new=1-e*factor
    assert new<old
# If the cubic term in d is dropped, either sign of U-D occurs.
assert 1 > s0*Q('5.55')
assert Q('1.5')*Q('1.90')+Q('.375')*Q('1.001')**2<Q('3.23')
assert 1>s0*Q('3.23')
print('PASS tests for losing the offset or the alternating compensator')
