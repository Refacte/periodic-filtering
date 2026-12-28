"""Independent short checks for Theorems 266--271 and the sharpened radial tests.
No project code imports. Use the recorded physical and numerical premises of
Sections 560, 708--709, 747 and 751. The conditional final table requires
the separate all-node evidence specified in Section 747.
"""
from flint import arb as B, acb as Z, ctx
from pathlib import Path
from math import factorial, perm
import json, hashlib, re

if not __debug__: raise RuntimeError('Assertions required')
ctx.prec=1100
def read(f,digest):
    s=Path(f).read_bytes()
    assert hashlib.sha256(s).hexdigest()==digest
    return s.decode()
r=B(2)**-24
pi=B.pi()
A=2*pi*pi
jpi=Z(0,pi)
s=B(2)**-236
assert s.exp()<1+2*s
data,_=json.loads(read('chart125.json','5fb4ce7a41c51b1d33d0d98567456519b04775eb497e59cf111b814a1cdc554f'))
tracks=json.loads(read('proj125.json','bb55d405f88d1a6c701885bdc10728e9890849a33bf210a81b4ac137bca02466'))
assert len(tracks)==12 and all(len(v)==15 for v in tracks)
assert len(data)==6 and all(len(v)==16 for v in data)
# Recover low orders without paying the degree-fourteen price.
h=68*pi
fac=h.exp()
N=5000
w=(B('5.5')/B(N).sqrt())**222
amp=10**26*B(N)**2*B(N).sqrt()*w
alias=(-156*pi).exp()/(1-(-144*pi).exp())+(-209*pi).exp()/(1-(-228*pi).exp())
force=10**4*B('4e-220')+10**6*2600*B(2600).sqrt()*B('1e-225')
tau=B('1e-11')*r**14
assert fac*(amp*2**14/(1-B(2)**B('-94.5'))+alias+force)<tau
zeta=Z(B(3).sqrt()/2,B('.5'))
total=[]
for k in range(15):
    assert fac*(amp*2**k/(1-B(2)**(k-B('108.5')))+alias+force)<tau
    z=sum(Z(B(row[k][0]),B(row[k][1]))*zeta**j for j,row in enumerate(tracks))*fac/12
    total.append((z+Z(B(0,tau),B(0,tau)))/r**k)
print('PASS common scaled harmonic radius',tau.str(8))
# Exponentiate by a terminating polynomial in the nonconstant part.
def mul(a,b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(15)]
def exp(a):
    y=[Z(1)]+[Z(0)]*14
    p=y.copy()
    u=[Z(0)]+a[1:]
    for j in range(1,15):
        p=mul(p,u)
        y=[v+t/factorial(j) for v,t in zip(y,p)]
    return [v*a[0].exp() for v in y]
H=[B(1)/(k+1) for k in range(16)]
sig=[B(t)/r**k for k,t in enumerate(data[2])]
Y=[(B(t)+B(0,'1e-95'))/r**k for k,t in enumerate(data[5])]
e=[]
for k in range(15):
    e.append(H[k+1]-sum(H[k-i]*e[i] for i in range(k)))
c=total
v=[q.conjugate() for q in c]
ext=exp([Z(A*(sig[k]-e[k])) for k in range(15)])
ep=exp([jpi*y for y in Y[:15]])
em=[q.conjugate() for q in ep]
rpos=exp([Z(A*q) for q in e])
left=mul(mul(ext,H),mul(v,[p+jpi*t for p,t in zip(ep,c)]))
right=mul(mul(rpos,H),mul(em,c))
def hstar(k,z):
    return ((-1)**(k+1)*left[k].imag+(-1)**z*right[k].imag)/2
b=hstar(0,1)/pi
K=(hstar(0,0)-hstar(0,1))/(2*pi)
assert B('241.725963176696733517','4.10e-19').contains(K)
assert B('4503064022.2138559861','5.24e-11').contains(b+K)
assert K>0 and b>4503063779
co=[[A**k*hstar(k,z)/(b*pi) for k in range(15)] for z in [0,1]]
for row in co:
    assert all(v>0 for v in row)
    assert 577<row[1]<578 and 206000<row[2]<206100
assert 2*K/b>B('1.01e-7')
a,d=co[1][1:3]
x0=(2*a/s).sqrt()
shift=d/a-2*a/3
kap=x0+shift
kstar=11292565130734167556778052681891166502
assert B('-28.13')<shift<B('-28.11')
assert B(kstar-1)+B('.12179051')<kap<B(kstar-1)+B('.12179052')
assert kap-B('1e-18')>kstar-2 and kap+2+B('1e-18')<kstar+2
assert kap<kstar<kap+2
print('PASS b',b.str(65))
print('odd numerators',a.str(62),d.str(62))
print('kappa',kap.str(60))
print('PASS unique even minimizer',kstar)
# Audit geometric and factorial bounds directly.
R=B('.202895118378028313')
def geo(m):
    return B('.0485')*A**(m+1)/(R**(m+2)*b*factorial(m)*(m+2)*B(m+2).sqrt())
def base(m):
    return sum(t/perm(m,j) for j,t in enumerate(co[m%2][:11]))
def C(m):
    return base(m)-geo(m)
assert min(C(m) for m in range(249,800))>2
assert A/R<100 and 800*geo(800)<B('1e-380')
assert min(v[1] for v in co)-B('1e-380')>577
assert B('1.12e37')<x0<B('1.14e37')
for q in [x0/2,2*x0]:
    assert 577/q+s*q/2>B('1.15e-34')
assert 8*a<5000
t=B('1e-4')
assert (5000*t*(1+2*t)).exp()*sum(v*(t/(1-10*t))**j for j,v in enumerate(co[1][:11]))<3
assert (6/t**4)/(1-2/x0/t)<B('1e17')
assert (2*x0+2)*s<B('3e-34')
assert 2*(B('1e-380')+B('1e-740'))*2<B('1e17')/(2*x0)**4
assert B('1e18')*4/x0**2/(2*s*x0)<B('1e-20')
assert 16*a/3+2*d/a<4000 and 8*a+4*d/a<7000
assert (5*10**7+7*10**7)/x0+B('1e-20')<B('1e-18')
print('PASS rays, analytic reciprocal-degree remainder and signed shift')
def cap(k):
    return (s*k).exp()*B('6.327e28')*(2*s)**12/(132*b*s)
assert cap(2*x0+2)<B('1e-740')
def price(k):
    return (base(k-1)+B(0,'1e-380'))*(s*k).expm1()/(s*k)+B(0,'1e-740')
assert price(34*2**118)-1<B('1.02263e-34')
assert (2*s*(a-B('1e-380'))).sqrt()>B('1.02261e-34')
excess=price(kstar)-1
assert B('1.02261845800677439178141559621285806086704661502958896155267e-34')<excess<B('1.02261845800677439178141559621285806086704661502958896155269e-34')
print('PASS price excess over one',excess.str(64))
# Avoid subtracting independently rounded amplitudes at nearby frequencies.
def diff(i,j):
    return sum(v*((s*i).expm1()/(s*i*perm(i-1,u))-(s*j).expm1()/(s*j*perm(j-1,u))) for u,v in enumerate(co[1][:11]))+B(0,'1e-378')
for i in [kstar-2,kstar+2]:
    val=diff(i,kstar)
    assert val>(B('1.79916e-108') if i<kstar else B('1.40849e-108'))
    print('PASS neighboring gap',i-kstar,val.str(20))

# The radial cover. Locate both g roots and the unique f root by guarded Newton,
# then enclose by inverse monotonicity at rationally padded endpoints.
def g(x):
    return (-x).expm1()**2/x
def gp(x):
    return (1-(-x).exp())*((1+2*x)*(-x).exp()-1)/x**2
def f(x):
    return 4*(x/2).sinh()**2/x
def fp(x):
    return (2*x*x.sinh()-4*(x/2).sinh()**2)/x**2
def root(w,v,y,x,increasing):
    for _ in range(17):
        x=(x-(w(x)-y)/v(x)).mid()
    lo=x-B('1e-156')
    hi=x+B('1e-156')
    assert lo>0
    if increasing:
        assert w(lo)<y<w(hi)
    else:
        assert w(lo)>y>w(hi)
    return lo.union(hi)
beta=(1+B(2).sqrt()).log()
assert gp(beta)>0>gp(2*beta)
assert g(beta).overlaps(g(2*beta))
assert B('.389330648843')<g(beta)<B('.389330648844')
assert f(250*2**226*s)<g(beta)<250*2**227*s
counts=[]
for txt,n in zip(['.39','.38','.35','.3','.25','.1','.05','.01','.001'],[232,183,123,85,66,35,27,17,11]):
    y=B(txt)
    lo=root(g,gp,y,y,True)
    hi=root(g,gp,y,1/y,False)
    z=root(f,fp,y,y,True)
    rr=hi/lo
    assert 250*rr**(n-1)*s<z<250*rr**n*s
    k=250
    for j in range(n):
        assert k*s<z
        v=(rr*k).floor().unique_fmpz()
        assert v is not None
        k=int(v)+1
    assert k*s>z
    counts.append(n)
print('PASS real and integer scale counts',*counts)
# Optimal attenuation on the first band of the exact margin.
T={m:1-1/C(m) for m in range(249,2501)}
hstar=(T[249]/T[580]).log()/331
a0=B('.95662')
h0=B('.001052')
assert a0<T[249] and h0>hstar
rivals=[((T[249]/T[m]).log()/(m-249),m) for m in range(250,2501) if m!=580]
assert all(hstar>v for v,m in rivals)
runner,m=max(rivals,key=lambda row:float(row[0]))
assert all(m==i or runner>z for z,i in rivals)
print('PASS exact attenuation a,h,runner-up',T[249].str(19),hstar.str(18),m,runner.str(18))
assert hstar>B('.00105')
assert T[249]*(-hstar*(2500-249)).exp()<B(577)/(2500+577)
assert hstar.exp()>1+1/B(2500+577)
print('PASS infinite tail and rounded parameters',a0.str(6),h0.str(6))
# Full mean-square price differs from projected mean-square by an explicit
# bank integral. Evaluate the logarithmic integral exactly up to ball rounding.
from math import comb
hh=[B(2).log()]
for i in range(1,12):
    hh.append(B(1)/i-hh[-1])
II=sum((-1)**(i+j)*comb(11,i)*comb(11,j)*(hh[i]+hh[j])/(i+j+1) for i in range(12) for j in range(12))
assert 0<II<1
Nlo=II*s**21*(B('6.3262e28')/(11*b))**2*(-502*s).exp()
Nhi=II*s**21*(B('6.3266e28')/(11*b))**2*(26*s).exp()
assert B('1.7407e-1457')<Nlo<Nhi<B('1.7410e-1457')
print('PASS bank integral I, squared negative tail',II.str(13),Nlo.str(12),Nhi.str(12))
# Conditional obstruction in the unmodeled test. Theorem 262's last arithmetic
# is taken as input. Keep both signs of all costs, without using the centers
# as exact. Check a weaker obstruction using only the rounded lower outputs.
table=read('samplecheck127.log','2a40304c1a4bb246b65e1bee1194aa146d133a26d94d52efbc91926fd6b5e17d').splitlines()
debits=[]; lo=[]; weighted=[]; second=[]; trial=[]
for m,Xlow,amp in [(249,'28.54','8.27e1122'),(250,'28.28','1.031e1127'),(251,'27.98','1.281e1131')]:
    text=next(v for v in table if v.startswith('%d X '%(m+2)))
    X,fixed=map(B,re.findall(r'\[[^]]+\]',text)[:2])
    X+=B(0,(fixed+B(amp)*B('6.33e-1137')).upper())
    d0=X*226*227/(m*(m-1))-C(m)
    d1=B(Xlow)*226*227/(m*(m-1))-C(m)
    assert 0<d1<d0
    assert B(['.664222','.631412','.569451'][m-249])<d0<B(['.664224','.631606','.631669'][m-249])
    assert f(250*s)>B('1e-69') and B('1e-740')/f(250*s)<B('1e-600')
    sec=(s*(m+1)).expm1()/(s*(m+1))*d0+B(0,'1e-740')
    assert sec>d1
    assert B(['.664222','.631412','.569451'][m-249])<sec<B(['.664224','.631606','.631669'][m-249])
    debits.append(sec.lower()**2)
    lo.append((d1-B('1e-740'))**2)
    second.append((B(250)/(m+1)*d0.lower()-B('1e-600'))**2)
    weighted.append(((1-a0*(-h0*(m-249)).exp())*d0)**2)
    trial.append((d0-B('.7354')*B('.95')**(m-247))**2)
    print('conditional m, d interval endpoints',m,d0.lower().str(11),d0.upper().str(11))
print('conditional unmodeled squared lower, cover lower',sum(debits).lower().str(11),sum(second).lower().str(11))
print('conditional rounded lower, attenuated squared upper, fitted upper',sum(lo).lower().str(11),sum(weighted).upper().str(11),sum(trial).upper().str(11))
assert sum(lo)>B('1.14')
assert sum(debits)>B('1.1641') and sum(second)>B('1.15585')
assert sum(weighted)<B('.002439') and sum(trial)<B('.00107')
# Uniform minimax for two starting indices.
# Five alternating contacts in the full minimax dilation problem.
from flint import arb_mat as Mat
ctx.prec=380

def minimax(j0,I,center,rounded,ulow,uhigh,cap0):
    q=T[j0]
    def charge(m):
        if m<800: return C(m)
        return base(m)+B(0,'1e-380')
    C4=[charge(m) for m in I]
    def system(x):
        p,h,g,u=x
        j=[];v=[]
        for i,(c,m) in enumerate(zip(C4,I)):
            n=m-j0
            z=(-h*n).exp()
            w=(-g*n).exp()
            v.append([c*(1-(q-p)*z-p*w)-(u if i%2==0 else 1)])
            j.append([c*(z-w),c*n*(q-p)*z,c*n*p*w,-int(i%2==0)])
        return Mat(v),Mat(j)
    x=list(map(B,center))
    v,J=system(x)
    M=J.inv()
    rB=B('1e-22')
    xI=[y+B(0,rB) for y in x]
    w,JI=system(xI)
    E=M*JI
    assert max(sum(abs(E[i,j]-int(i==j)) for j in range(4)) for i in range(4))<B('1e-14')
    assert max(abs((M*v)[i,0]) for i in range(4))<B('1e-24')
    p,h,g,u=xI
    assert 0<p<q<1 and 0<g<h
    assert B(ulow)<u<B(uhigh)
    z,w=(-h).exp(),(-g).exp()
    rows=[]
    for rr in (z,w):
        powers=[(-1)**(i+1)*rr**(m-j0) for i,m in enumerate(I)]
        rows.append(powers)
        rows.append([t*(m-j0) for t,m in zip(powers,I)])
    sol=Mat(rows).solve(Mat([[-1],[0],[-1],[0]]))
    assert min(sol[i,0] for i in range(4))>B('.0014')
    print('PASS starting m =',j0,'minimax fixed point, optimum',u.str(23))
    print('PASS positive dual coefficients after leading one',*[sol[i,0].str(10) for i in range(4)])
    # Rounded values decrease both masses and increase both log steps.
    q0,p0,h1,g1=map(B,rounded)
    assert 0<p0<p and 0<q0-p0<q-p and h1>h and g1>g
    assert 0<(q-q0)+28000*((h1-h)+(g1-g))<B('.000005')
    z1,w1=(-h1).exp(),(-g1).exp()
    for m in range(j0,28000):
        n=m-j0
        c=charge(m)
        prod=c*(1-(q-p)*z**n-p*w**n)
        if m!=j0 and m not in I:
            assert 1<prod<u,(m,prod)
        prod1=c*(1-(q0-p0)*z1**n-p0*w1**n)
        assert 1<prod1<B(cap0),(m,prod1)
    n=28000-j0
    assert (28000+577)*((q-p)*z**n+p*w**n)<577
    assert g.exp()>1+1/B(28000+577)
    assert max(base(28000),base(28001))<B('1.03')<u<B(cap0)
    print('PASS all margins through 27999, infinite tail and rounded implementation')

    return p0,q0,z1,w1
p0,q0,z1,w1=minimax(249,[295,605,2344,23483],
    ['.0649085608764766480299407','.0011411718538348569152413',
     '.0000421848935443682898080','1.1069342820974157120124031'],
    ['.95662522','.06490856','.001141172','.00004218490'],
    '1.10693428209741571201','1.10693428209741571202','1.106935')
minimax(253,[299,607,2264,18387],
    ['.0822085484602008356138218','.0011701649341847563031827',
     '.0000537321737356874424685','1.0969509851283957779093454'],
    ['.953715089','.0822085484','.00117016494','.00005373218'],
    '1.09695098512839577790','1.09695098512839577791','1.096952')
cost=sum(((1-(q0-p0)*z1**j-p0*w1**j)*B(x))**2 for j,x in enumerate(['.664224','.631606','.631669']))
assert cost<B('.00244')
print('conditional rounded three-trace cost upper',cost.str(10))

# Near-attainment of the first Fourier lower bound in the L1 comparison.
# Verify only ordinary-sized constants; the proof uses two symbolic cutoffs.
a0L=B('.664222').union(B('.664224'))
a1L=B('.631412').union(B('.631606'))
a2L=B('.569451').union(B('.631669'))
aL=a1L/((a0L-B('.003'))*B('.99'))
bL=a2L/((a0L-B('.003'))*B('.98'))
assert 0<aL<B('.965') and 2*aL**2-1<B('.863')<B('.878')<bL<B('.975')
assert 26<(C(252)+B(0,'.665'))*252*251/(226*227)<28
lmax=B('6.3266e28')*(11*s).exp()*s**10/(11*b)
lmin=B('6.3262e28')*(s/2)**11/(11*b*B(1).exp()*s)
assert lmin>B('7e-697') and lmax<B('5e-693')
assert 2*lmax*(1+B('1e689'))<B('.0011') and 1000*lmax**2<1
assert lmin*B('1e700')>7000
print('PASS L1 moment, fourth-reading compatibility and spectral bounds',lmin.str(13),lmax.str(13))
