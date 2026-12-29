"""Fresh exact positions. Three Fourier methods and separate charges."""
from flint import arb as B,acb as C,ctx
from math import factorial
from evidence133 import verify,P,price,Q,sys
import json,hashlib,gzip
aliases=[('1.67','1.4e-45'),('1.22','2e-148'),('.977','2e-240')]
assert __debug__ and len(sys.argv)<=2
data=verify(P(sys.argv[1]) if len(sys.argv)>1 else P('circle133'))
assert list(data)==list(range(215))
raw=gzip.decompress(P('jets118.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
low=json.loads(raw)[-1]
del raw
assert low[0]==0 and len(low[1])==63
ctx.prec=340
coeff=[B(u).mid()*2**(18*i) for i,u in enumerate(low[1])]
N=429
charges=[price(row) for row in data.values()]
q=(2*sum(charges)-charges[0])/N
ctx.dps=1850
def convert(x):return B(x.numerator)/x.denominator
mean=convert(q)
r=B('5900000e-12')
J,M=2450,21000
H=[]
residual=[]
for i,(_,_,_,h,(x,y)) in data.items():
    w=C(B(2*i)/N).exp_pi_i()
    z=w*r
    u=C(convert(x),convert(y))
    assert u.is_exact() and ((i==0)==(u.imag==0))
    lowval=coeff[-1]
    for v in reversed(coeff[:-1]):lowval=lowval*z+v
    residual.append(-(1-z).log()/(2*z)*(u-lowval))
    H.append((w.conjugate(),-u*(1-z).log()/(2*z)))
assert sum(abs(v)*B(4096)**(-i) for i,v in enumerate(coeff))<2
ht=C.dft(residual+[u.conjugate() for u in residual[:0:-1]])
assert len(ht)==N and all(u.imag.contains(0) for u in ht)
poly=B(4096)**62*r**N/(1-r**N)
assert poly<B('1e-2004')
A=2*B.pi()**2
d=B('4503063780.4878928094','1e-8')
X={}
def fixed(k,fac):
    assert k<=323 and (1000-k-33)*(J-360)>360*J and k+1<992
    assert 2*(k+1)*B('1.5e10')/B('.81')<B('2.1e13')
    eta=(B(M)/J)**(k+5)*B('.2')*M*(B('1.155')/(B('.03248')*B(M).sqrt()))**2002
    assert 9*eta<B('1e-56') and 18*eta*B('2.1e13')<B('1e-600')
    def alias(g,cap):
        return B(cap)/(B(g)**k*((B(g)/(4096*r))**N-1))
    return tuple(fac*4096**k*t for t in (eta*18*88008/B('.81'),sum(alias(g,cap) for g,cap in aliases)))
print('mean bound',mean.str(10))
for n in range(229,325):
    k=n-1
    h0=(H[0][1].real+2*sum((a**k*x).real for a,x in H[1:]))/N
    lo=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
    hi=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
    fac=A**k/(factorial(k-3)*226*227*d)
    center=fac*(lo.union(hi)+(-1)**k*h0/r**k+B(0,poly))
    amp=fac/r**k
    c,l=fixed(k,fac)
    fee=c+l+amp*mean
    X[n]=center+B(0,fee)
    if n==324:finalCharges=(amp,mean,c,l,center)
    print(n,'center, remote, alias, measured, lower, upper',center.str(12),*[v.str(7) for v in [c,l,amp*mean]],X[n].lower().str(12),X[n].upper().str(12))
# Different Fourier path: transform raw ordinates on the full grid.
# Apply h(z)/(2z) by a cyclic convolution, no logarithms in this route.
ctx.dps=1850
def raw_transform(xy):
    t=[C(convert(x),convert(y)) for x,y in xy]
    values=t+[v.conjugate() for v in reversed(t[1:])]
    assert len(values)==429 and all(v.is_exact() for v in values)
    hat=C.dft(values)
    assert all(a.imag.contains(0) for a in hat)
    width=max(abs(z).upper() for z in values)*r**300/(2*(1-r))
    assert width<B('1e-1530')
    weights=[r**l/(2*l+2) for l in range(300)]
    def read(k):
        return B(0,width)+sum(hat[(k-l)%N].real*u for l,u in enumerate(weights))/N
    return read

new=raw_transform([v[-1] for v in data.values()])
for k in range(228,324):
    h0=(H[0][1].real+2*sum((a**k*x).real for a,x in H[1:]))/N
    assert new(k).overlaps(h0) and abs(new(k)-h0)<B('1e-1470')
    third=ht[k].real/N+r**k*(sum(v/(2*(k-l+1)) for l,v in enumerate(coeff))+B(0,poly))
    assert third.overlaps(h0) and abs(third-h0)<B('1e-1470')
print('PASS 96 logarithmic vs cyclic vs held polynomial transforms')
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    import adverse126 as cut
ctx.dps=100
z={};y={};s=[B(0),B(0)]
for k in range(250,323):
    c=1+(2*cut.K/cut.b if k%2==1 else 0)
    m=k-1
    g=226*227*X[k+1]/(m*(m-1))
    z[k]=g/c-1
    y[k]=g-(cut.C(m)+cut.geo(m))
    if k<252:continue
    rr=B(k-21)/(k+3)
    v=z[k]-rr*z[k-2]
    t=y[k]-rr*y[k-2]
    s[k%2]+=max(B(0),-t.lower())**2/(1-rr*rr)
    print('centered',k,z[k].lower().str(9),z[k].upper().str(9),'diff lower',v.lower().str(9),'unshifted price through k',s[k%2].str(9))
assert X[229]<B("-4.30") and X[230]>B("16.88")
assert all(v>0 for n,v in X.items() if 230<=n<=308)
assert all(1<=1+(2*cut.K/cut.b if k%2==1 else 0)<B('1.000001') for k in range(250,323))
assert all(z[k]-B(k-21)/(k+3)*z[k-2]>B('.47027') for k in range(252,308))
for end in (307,320,321,322):
    low=min(((z[k]-B(k-21)/(k+3)*z[k-2]).lower(),k) for k in range(252,end+1))
    print('least lower margin through',end,low[0].str(10),'at',low[1])
for k in (322,323,324):
    c=1+(2*cut.K/cut.b if k%2==1 else 0)
    gate=B((k-1)*(k-2))/(226*227)*c*(1+B(k-21)/(k+3)*z[k-2])
    print('zero-debit target X',k+1,'>',gate.upper().str(10))

assert q<Q('5e-1425')
assert all(X[j]>0 for j in range(230,324))
assert all(z[k]-B(k-21)/(k+3)*z[k-2]>B('.40') for k in range(252,322))
assert X[323]>15 and X[321]<B('21.5')
assert z[322]>6 and z[320]<10 and z[322]-z[320]/2>1
print('PASS positive signs 230..323, original lower bound .40 through k=321 and final half factor >1')
for k in (320,321,322):
    for j in range(k-2,311,-2):
        prod=B(1)
        for h in range(j+2,k+1,2):prod*=B(h-21)/(h+3)
        L=(z[k]-prod*z[j]).lower()
        if L>0:
            print('shortest certified group ending at',k,'starts after',j,'margin',L.str(10))
            break
    else:raise AssertionError(k)

from boxes133 import parity
from sample133 import interval
box={k:(Q(226*227)*Q(interval(str(X[k+1].lower().str(12)))[0])/((k-1)*(k-2)*Q('1.000001')),
         Q(226*227)*Q(interval(str(X[k+1].upper().str(12)))[1])/((k-1)*(k-2))) for k in range(270,323)}
assert all(v[0]>7 for v in box.values())
assert parity(272,322,box)==(0,0)
print("PASS independent box reserve >7, optimized debit exactly zero in both parities up to k=322")

amp,mean,c,l,center=finalCharges
assert X[324].contains(0)
assert amp*mean>20000 and c<9 and l<6
print('PASS last reading includes zero. Conservative estimate of measurement cost', (amp*mean).str(11))
print('X324 measurement floor using the cheapest representative', (amp*convert(min(charges))).str(10))
print('X324 largest mean for the sign at this center', ((center-c-l)/amp).lower().str(11))
