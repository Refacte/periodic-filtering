"""Independent integer and rational checks of Theorems 224-228 and the sharp radius.
Run python -B walkcheck124.py here. No numerical packages. No old Python imports.
Inputs are the stored X intervals and the endpoint estimates of Sections 540 and 560.
This tests comparison bounds, not the magnitude of the unknown physical tail.
"""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from math import isqrt, perm, factorial
from pathlib import Path
from functools import cache
import re

if not __debug__:
    raise RuntimeError("enable assertions")

# Rounding uses integers. Decimal powers supply proposals for a later exact test.
D = 10**45
def down(q):
    return q.numerator // q.denominator
def up(q):
    return -down(-q)
def out(x, y):
    return F(down(x*D),D), F(up(y*D),D)
def pair(x):
    return (x,x)
def plus(*boxes):
    return sum(x for x,y in boxes),sum(y for x,y in boxes)
def times(a,t):
    l,h = a
    return (l*t,h*t) if t>=0 else (h*t,l*t)
def midrad(c,r):
    return F(c)-F(r), F(c)+F(r)
def bounds(a,l,h):
    assert F(l) < a[0] <= a[1] < F(h), (float(a[0]),float(a[1]),l,h)
def sqrtbox(q):
    t=isqrt(down(q*D*D))
    return F(t,D),F(t+1,D)
def atan(d,n):
    return sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n))

pl,ph=out(16*atan(5,38)-4*atan(239,11),16*atan(5,39)-4*atan(239,10))
bounds((pl,ph),'3.14159265358979323','3.14159265358979324')
R=F('0.202895118378028313')
amp=F('.0485')
endpoint=Path('endpoint111.log').read_text().splitlines()
line=next(t for t in endpoint if t.startswith('PASS physical log constants K, L '))
K,L=[midrad(x,y) for x,y in re.findall(r'\[([0-9.]+) \+/- ([0-9.e-]+)\]',line)]
bl,bh=plus(L,times(K,-1))
assert 0<bl<bh
models=[]
for line in Path('diag114-34.txt').read_text().splitlines():
    if line.startswith('amplitudes '):
        _,slot,left,right=line.split()
        assert int(slot)==len(models)
        models.append((F(left),F(right)))
assert len(models)==34
X={}
for line in Path('allorders122.log').read_text().splitlines():
    data=re.fullmatch(r'(\d+) \[([0-9.e+-]+) \+/- ([0-9.e+-]+)\] [+-]',line)
    if data:
        n,c,r=data.groups()
        if 229<=int(n)<=247:
            X[int(n)-2]=midrad(c,r)
assert sorted(X)==list(range(227,246))
assert X[245]==(F('24.97'),F('35.03'))

@cache
def correction(parity,k):
    if not k:
        return pair(F(1)) if parity else (1+2*K[0]/bh,1+2*K[1]/bl)
    l,r=models[k]
    h=-(-1)**k*l-(-1)**parity*r
    assert h>0
    return out(h*2**k*pl**(2*k-1)*(1-F('1e-7'))/bh,
               h*2**k*ph**(2*k-1)*(1+F('1e-7'))/bl)
al,ah=out(2*pl**2/R,2*ph**2/R)
assert ah<100
# g_m = (A/R)^(m+1) / (R b m!) before division by (m+2)^(3/2).
glo,ghi=out(al/(R*bh),ah/(R*bl))
geom={}
for m in range(1,601):
    glo,ghi=out(glo*al/m,ghi*ah/m)
    if m>=227:
        n=m+2
        l,h=sqrtbox(F(n))
        geom[m]=out(glo/(n*h),ghi/(n*l))
assert amp*geom[600][1]<F('.01')
@cache
def C(m):
    return plus(*(times(correction(m%2,k),F(1,perm(m,k))) for k in range(11)),
                times(geom[m],-amp))
@cache
def phi(m):
    return F(perm(m,11),2*perm(246,10))
def raw(m):
    return times(X[m],F(227*226,perm(m,2)))
def d(m):
    return plus(raw(m),times(C(m),-1))
def Z(m):
    return times(d(m),phi(m))

# 224. Form the full 4 by 4 quadratic forms. The unknown amplitudes are
# common to an entire parity. Group their exact multipliers before enclosing.
def test(j,v,c):
    triples=[(j+2*a+2*b,v[a]*v[b]) for a in range(4) for b in range(4)]
    def form(row):
        return plus(*(times(row(m),x) for m,x in triples))
    slope=form(geom.get)
    f=plus(form(raw),times(slope,F(c)))
    for k in range(11):
        f=plus(f,times(correction(j%2,k),-sum(F(x,perm(m,k)) for m,x in triples)))
    return f,slope
for j,(a,b) in enumerate([('-.281','-.28'),('-.104','-.103'),('-.030','-.029'),('-.00060','-.00058')],227):
    f,s=test(j,[14,-110,195,-100],amp)
    bounds(f,a,b)
    assert s[1]<0
f,s=test(227,[10,-89,164,-86],'.04829')
assert f[1]<F('-.0164') and s[0]>610
f,s=test(227,[10,-86,158,-83],'.04829')
assert f[1]<F('-.0111') and s[1]<-50
assert all(d(m)[0]>d(m+1)[1]>0 for m in range(239,244))
print('PASS 224 six affine Hankel witnesses including both strict slope bounds')

# 225. Seeds and operator. Polynomial identities after clearing denominators
# have degree at most 7 (degree 8 terms cancel), so eight points suffice.
bounds(d(243),'.904','.905')
bounds(d(244),'.857','.860')
for m in range(245,253):
    den=perm(m-5,2)
    num=perm(m-11,2)
    assert m*(den-num)==12*den+30*m-360
    assert num*perm(m-5,6)==den*perm(m-7,6)
    h=m*perm(m-2,3)
    assert h*m*(m-1)==m*perm(m,5)
    assert h*den==m*perm(m-2,5)
assert (F('.905')**2+F('.860')**2)*244/22 < F('4.18')**2
assert F('4.18')+F(220,11)<F('24.2469')
print('PASS 225 coercivity identities, Euler shift, seeds and budget')
# 226-227. Check both parities separately, without square roots.
for j,m0,m1,l,h,a,b in [(243,261,279,'1491.807','1491.809','407.884','407.886'),
                         (244,262,280,'1533','1534','419','420')]:
    def costs(m):
        n=(m-j)//2
        x,y=plus(times(C(m),phi(m)),Z(j))
        assert x>0
        return (x*x/n,y*y/n),(x/n,y/n)
    first=costs(m0)[0]
    second=costs(m1)[1]
    bounds(first,F(l)**2,F(h)**2)
    bounds(second,a,b)
    for m in range(j+2,600,2):
        e,r=costs(m)
        if m!=m0:
            assert e[0]>first[1]
        if m!=m1:
            assert r[0]>second[1]
    assert F('.99')*phi(600)/600>1534
    print('PASS 227 parity',j,'unique minimum frequencies',m0,m1)
for m in range(229,245):
    bounds(plus(Z(m),times(Z(m-2),-1)),-10,0)
bounds(Z(243),'92.97320','92.97373')
bounds(Z(244),'92.38360','92.50765')
print('PASS 227 sixteen declines and sharpened anchor boxes')

# Additional scope: the outward-printer hypothesis in Section 675 gives
# d_245>.690. A lower bound -.32 already suffices for these comparisons.
bounds(tuple(x*x/9 for x in plus(times(C(262),phi(262)),Z(244))),
       F('1533.424')**2,F('1533.467')**2)
bounds(times(plus(times(C(280),phi(280)),Z(244)),F(1,18)),
       '419.139','419.147')
for m in range(247,600,2):
    n=(m-245)//2
    h=C(m)[0]*phi(m)-F('.32')*phi(245)
    assert h>F('419.147')*n and h*h>F('1533.467')**2*n
assert (F('.99')*phi(600)-F('.32')*phi(245))/600>1534
assert F('28.39')*perm(227,2)/perm(245,2)-C(245)[1]>-F('.32')
print('PASS X247 > 28.39 suffices for sharp radii at 262 and 280 from m=246')

# 228. Directed integer bounds on 50th roots. The last integer comparison
# alone validates the proposal, regardless of Decimal fractional powers.
N=1926
w={245:(0,0)}
den=2*perm(246,10)
with localcontext() as ctx:
    ctx.prec=65
    for m in range(246,4097):
        t=perm(m,11)
        i=int(D*(Decimal(m)/246)**Decimal('8.42')*(Decimal(den)/t)**2)
        a=pow(m,421)*pow(den,100)*pow(D,50)
        b=pow(246,421)*pow(t,100)
        assert pow(i,50)*b <= a < pow(i+1,50)*b
        w[m]=(i,i+1)
def envelope(j,n):
    m=j+2*n
    x=F(w[m][1],D)
    s=x*m/24
    t=s+x*m*m/528
    return s,t
ray=sum(min(i,18)**2*w[244+2*i][0] for i in range(1,53))
assert F(ray,18*D)>F('.004')
ss=tt=0
for j in [243,244]:
    s,t=envelope(j,N)
    ss,tt=max(s,ss),max(t,tt)
    assert s+F(sum(w[j+2*i][1] for i in range(1,N+1)),D)<F('.001')
    a,b=envelope(j,478)
    assert 2*b<F('.006109')
tail=2*(2*94**2*ss+(N*ss+tt)*290**2)
assert tail<F('8e-11')
assert 2*F('.001')*94**2<24**2
assert F('8e-11')/F('.004')/579<F('4e-11')
assert F('.004')**2*192**2>F('.001')*F('24.2469')**2
bounds(C(245),'24.6661','24.6662')
assert phi(245)>110
scale=F(perm(245,2),perm(227,2))
assert 28<F('24.6661')*scale<(F('24.6662')+F(286,110))*scale<33
print('PASS 228 weights, tail < 8e-11, finite radius gap < 4e-11, original 247 constraint')

def shoot(j,lam,n=N,load=0):
    # Normalize with terminal state 1. Each interval endpoint has divisor D.
    pl=ph=D
    ql=down(load*D)
    qh=up(load*D)
    a,b=lam.numerator,lam.denominator
    el=eh=dl=dh=0
    for i in range(n,0,-1):
        l,h=w[j+2*i]
        dl+=pl*pl*l
        dh+=ph*ph*h
        ql+=l*pl//D
        qh+=-(-h*ph//D)
        el+=ql*ql
        eh+=qh*qh
        pl-= -(-qh*b//a)
        ph-= ql*b//a
        assert 0<pl<=ph and 0<ql<=qh
    S=(F(ql,ph),F(qh,pl))
    E=(F(el,ph*ph)/lam**2,F(eh,pl*pl)/lam**2)
    B=(F(dl,ph*ph*D),F(dh,pl*pl*D))
    if not load:
        # Independent overlap of the direct output with S+lambda E.
        assert B[0]<=S[1]+lam*E[1] and S[0]+lam*E[0]<=B[1]
    return S,E,B
low=tuple(map(F,['92.97320','92.38360']))
high=tuple(map(F,['92.97373','92.50765']))
threshold=F('24.2469')
# Recheck the sufficient estimate of 228 at its original stopping points.
l0=F('.006109')
fee=F(0)
for j,z,limit in [(243,high[0],'.005029'),(244,high[1],'.003639')]:
    mass,_=envelope(j,478)
    g=shoot(j,l0,478,2*mass)[0]
    assert g[1]<F(limit)
    fee+=z*z*g[1]
assert fee+l0*F('289.87')**2<threshold**2
print('PASS 228 original finite upper bound by two-point linear shooting')
def sums(l,anchors):
    a,b=(shoot(j,l) for j in [243,244])
    return [plus(times(x,anchors[0]**2),times(y,anchors[1]**2)) for x,y in zip(a,b)]
l=F('.00610924757')
S,E,B=sums(l,high)
assert S[1]+l*F('289.870153')**2+tail<threshold**2
# Positive increments extremize the smaller anchor problem. Reuse the
# increments unchanged for larger anchors, which increases every output.
for l,r,t in [('.0061088715168','289.893857','24.2469'),('.006108868098','289.89523','24.247')]:
    S,E,B=sums(F(l),low)
    assert E[1]<F(r)**2
    assert B[0]>F(t)**2
    assert 94**2+2*94*F(r)+F(r)**2<384**2
    # The first increment has the sharper bound S_odd z / lambda.
    assert shoot(243,F(l))[0][1]*94/F(l)<192
    print('PASS finite comparison witness below',r,'exceeds',t)
print('PASS 289.870153 < exact open radius < 289.893857 under certified anchor boxes')
# A data-dependent formula resolves the remaining uncertainty in the anchors.
lo=sums(l0,low)
hi=sums(l0,high)
assert hi[0][1]<76
bounds((lo[1][0],hi[1][1]),F('289.842')**2,F('289.970')**2)
bounds(((threshold**2-hi[0][1])/l0,(threshold**2-lo[0][0])/l0),
       F('289.870')**2,F('289.894')**2)
e=F('3e-6')
assert 76*(F('.101')/289)**2 < l0*2*289*e
for j in (243,244):
    x,y=shoot(j,l0)[0]
    s=down(10**16*x)
    assert s<10**16*x<=10**16*y<s+1
    print('PASS unit coefficient',j,'floor at 1e16',s)
print('PASS analytic radius proxy error (-4e-11,3e-6) for each admissible pair')
