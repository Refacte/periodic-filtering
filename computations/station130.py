"""Rational stress cases, multiplier arithmetic and an interval enclosure for the known physical factors."""
from fractions import Fraction as F
from math import comb,factorial as fac,perm
import io,contextlib
assert __debug__
def debit(a,b,r):
    return max(r*a-b,0)**2/(1-r*r)
def price(rr,a,A):
    p=F(1)
    ps=[p]
    for r in rr:
        p*=r
        ps.append(p)
    cost=(A+p*a)**2/(1-p*p)
    x=a
    total=0
    for r,t in zip(rr,ps[1:]):
        y=r*x-(1-r*r)*p/t*(A+p*a)/(1-p*p)
        total+=debit(x,y,r)
        x=y
    assert x==-A and total==cost
    return cost
for n in (1,2,5,17,49,125):
    for p in (249,250):
        rr=[F(m-20,m+4) for m in range(p+2,p+2*n+1,2)]
        for a in (F(0),F(1,3),F(7)):
            for A in (F(0),F(1),F(17,2)):
                assert price(rr,a,A)>=A*A
for m in [*range(249,1200),2**159,2**166,10**80]:
    assert (m-12)*(m-13)*(m+4)-(m-20)*m*(m-1)==36*m+624
    assert 0<F(m-20,m+4)<1 and (m+4)**2<48*(m-8)*(m+1)
    ep=F(1,2**154)
    assert 17*F(1,2**159)<ep<1
    assert F(m-20,m+4)<(m-11-ep)*(m-12-ep)/(m*(m-1))
print("PASS 108 exact costs including both zero targets, beta comparison and shifted indices")
# Test the double block at arbitrary starting points, with linear feedback and the first nonlinear failure.
def prod(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]
for k in range(1,35):
    n=2*k+6
    x=[F(0)]*n
    new=[F(0)]*n
    for j in range(k,n):
        # (1-1/3-2z)x=z^k + (3-z)x^2 + z*x^3
        xx=prod(x,x)
        f=F(int(j==k))
        x[j]=F(3,2)*(f+2*x[j-1]+3*xx[j]-xx[j-1]+prod(xx,x)[j-1])
        new[j]=F(3,2)*(f+2*new[j-1])
    assert x[:2*k]==new[:2*k] and x[2*k]-new[2*k]==F(81,8)
print("PASS 34 implicit recurrence tests and nonzero first missed term")
d,V,rho,E=map(F,('1e-30','1e-31','2e-45','1e-57'))
assert F('9e-58')+3*(F('4e-93')+F('1e-76')+5*d*d)<E
A1=10**9*V*V+F('1e-88')
A0=10**20*(3*V+d)**2+F('1e-88')
assert 190000*E+130000000*A1<rho and F('.09')*d+F('2.7e-60')+rho<V
assert 130000000*(2*10**9*V+F('1e-80'))<F('2.61e-14')
M=8*(F('14e-80')+10*rho+A0)
assert M<F('1.354e-39') and 2*M/d<F('3e-9')
length=F(1,4096);eta=length/(2*(1-length))
assert 2/(1-eta)<F('2.001') and (1+eta)/2<F('.501')
r=F('4.9e-31')
p=F('1.61e-50')
assert F('2.001')*r+p<d and F('.501')*(p+M)<F('6.79e-40')
Psi=F('6.79e-40')
assert Psi/r<F('1.39e-9') and Psi/r**2/(1-Psi/r)<3*10**21
D=F('4.51e9')/comb(498,249)
assert D<F('1.55e-139') and F(20*4096,500)<164
assert 25*D*3*10**21*sum(164**i for i in range(22))<F('4e-70')
print("PASS enlarged quotient, Cauchy radii and first 22 nonlinear allowances")
# Check the beta integral without a Stirling table, via forward differences.
a=[(j+1)**12 for j in range(14)]
s=0
for i in range(13):
    s+=487*F(a[0]*fac(i),perm(486,i+1))
    a=[y-x for x,y in zip(a,a[1:])]
assert a==[0] and s==F(218533526708142685480677,14745386518521886817590)<15
assert F(500,499*237)<F(1,236)
B=2*10**6
eps=F('4e-48')
assert 0<B*D*10**40<1 and 15*B**2*D*10**80/(236*(1-B*D*10**40))<eps
assert 4*eps**2*(501+F(500**2,22)+F(500,23))<F('8e-91')
t=F('1e-42')
assert (1+t)*(1-F('1e-40'))+(1+1/t)*F('8e-91')<1
print("PASS exact beta sum",s,"and conditional all-order allowances")
# Read the saved grid. No new solves. This check does not certify the analytic hypotheses.
with contextlib.redirect_stdout(io.StringIO()):
    import readout129 as rd
cut=rd.cut
assert 0<cut.A<20 and 0<cut.b<4510000000
for k in range(250,272):
    m=k-1
    residual=226*227*rd.X[k+1]/(m*(m-1))-(cut.C(m)+cut.geo(m))
    assert abs(residual)<5
    if k<271:assert residual>0
    if k==271:print("m=270 residual",residual.lower().str(9),residual.upper().str(9))
print("PASS measured input to quadratic term, k=250..271, absolute values only at k=271")

from flint import arb
from math import prod
rho=F(1,4096)
E=(1-rho)/2
B2=(1+rho)/2
assert E==F(4095,8192) and B2+E==1
def ratio(k):return F(k-21,k+3)
def prefix(K,a,l):
    return prod(F(K+a-21+2*i,l+2-21+2*i) for i in range(12))
for a in (0,1):
    for d in range(5):
        K=272<<d
        direct=F(1)
        for l in range(K+a,2*K,2):
            direct*=ratio(l)
            assert prefix(K,a,l)==direct
            m=l-1
            assert F((m-10)*(m-11),m*(m-1))>ratio(l)
            assert F(m-2,m)-ratio(l)>F(20,m)
        assert direct<rho
        assert B2*(1-direct)**2-E*(1-direct**2)==(1-direct)*(rho-direct)
print("PASS both parity products for every prefix in the first five blocks")
def ball(t):return arb(t.numerator)/t.denominator
for a in (0,1):
    k=270+a
    g=226*227*rd.X[k+1]/((k-1)*(k-2))
    c=1+(2*cut.K/cut.b if (k-1)%2==0 else 0)
    assert 1<=c<arb("1.000001") and 12<g/c-1<22
    # finite near-sharp adversary at E+10^-9. This is not a physical trajectory.
    h=ball(E+F(1,10**9))
    x=arb(22)
    for j in range(31):
        K=272<<j
        r=ball(prefix(K,a,2*K-2+a))
        x=x*r-((1-r*r)*h).sqrt()
    K*=2
    # A proposed index. Only its exact parity, location and enclosure enter the proof.
    l=2*round(K*float(B2)**(-1/24)/2)+a
    assert K<=l<2*K and l%2==a
    r=ball(prefix(K,a,l))
    y=x*r-((1-r*r)*h).sqrt()
    assert y<arb('-1.0000000009')
    print("parity",a,"anchors above 12. Adversary at",l,"reaches",y.str(16))
print("PASS centered anchors and two finite attacks at the threshold plus 1e-9")
