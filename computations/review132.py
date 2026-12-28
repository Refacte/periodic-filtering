"""Audit of Refined131, two distinct data limits and a signed correction test.
Execute in the edition root with python -B. Uses saved dyadics, not a new site run.
"""
from pathlib import Path as P
import sys, hashlib, json, gzip
sys.path.insert(0,str(P.cwd()))
from fractions import Fraction as Q
from math import factorial
from flint import arb as B,acb as C,ctx
from evidence131 import verify
from sample131 import endpoints
assert __debug__
for name,digest in {
    'circle131/runs.jsonl':'f5aa0755693083d0712b2d47a31cd6789218961a3786e4f081932755879e3c33',
    'read131.log':'5d02b49f7d6e30064f03ea7684ded652a43511a8847575d7a229cc670bde5d1c',
    'fast122.py':'927112bcecf8f2e78b0f15d687a3afa93b600da27c57eb47ac4f7413656a1dbb',
    'refine130.py':'69f61cf3703e709ccd2b4ae23a9ba10adc0fd7248c216400cc0d513b6490149f',
    'alias130.py':'1662ef7f1bcac3190b34af41f7ae7fe71b80e9522bc228ad482828067d5302fd',
    'native125.py':'9adf343c9b2cb0fc264b2ec924faeb790205362cce6af54277f35977fa75b374',
}.items():
    assert hashlib.sha256(P(name).read_bytes()).hexdigest()==digest
# The printed endpoint table alone implies the stronger strict margin.
pairs=dict(enumerate(endpoints(),251))
gaps=[]
for k in range(252,278):
    c=Q(1000001,1000000)
    lo=Q(226*227*pairs[k+1][0],(k-1)*(k-2)*10**6)
    hi=Q(226*227*pairs[k-1][1],(k-3)*(k-4)*10**6)
    r=Q(k-21,k+3)
    gaps.append((lo-r*hi)/c-(1-r))
assert min(gaps)==gaps[-1]==Q(18188222139844,22079079079057)>Q('.8237763')
print('PASS rounded integers, least guaranteed gap at 277',min(gaps))
d=verify(P('circle131'))
assert list(d)==list(range(215))
assert max(x[1] for x in d.values())<Q('2.745e-1240')
assert max(x[0] for x in d.values())<Q('3.93e-1246')
assert max(x[2] for x in d.values())<Q('1.46e-1245')
def mean(k):return (2*sum(u[k] for u in d.values())-d[0][k])/429
def conv(q):return B(q.numerator)/q.denominator
ctx.dps=100
rho=B('6381510e-12')
a=4096*rho
b=B('4503063780.4878928094','1e-8')
A=2*B.pi()**2
def amp(k):return (A/rho)**k/(factorial(k-3)*226*227*b)
cost=[amp(278)*conv(mean(i))*w for i,w in enumerate([23900000000,11500000,4])]
print('279 regular, terminal, fold',*(x.str(11) for x in cost))
assert 46<cost[0]<47 and 791<cost[1]<792 and cost[2]<B('1.56e-8')
assert B('838.46539')<sum(cost)<B('838.46540')
# Rebuild the interpolant from the exact new positions. Subtract the held
# polynomial before taking Fourier coefficients. Use exp directly.
raw=gzip.decompress(P('jets118.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
ctx.prec=340
held=[B(x).mid()*2**(18*j) for j,x in enumerate(json.loads(raw)[-1][1])]
assert len(held)==63
del raw
ctx.dps=1690
rho=B(6381510)/10**12
a=4096*rho
A=2*B.pi()**2
b=B('4503063780.4878928094','1e-8')
y=[]
for i,(*_,(p,q)) in d.items():
    z=rho*C(0,2*i*B.pi()/429).exp()
    v=C(conv(p),conv(q))
    assert v.is_exact()
    t=held[-1]
    for u in reversed(held[:-1]):t=t*z+u
    y.append(-(1-z).log()*(v-t)/(2*z))
C0=C.dft(y+[t.conjugate() for t in y[:0:-1]])
assert len(C0)==429 and all(x.imag.contains(0) for x in C0)
norm=sum(abs(x)*(B('1.51')/a)**j/429 for j,x in enumerate(C0))
assert norm<B('2.215e-80')
print('coefficient sum at 1.51',norm.str(12))
# Shift precisely one coefficient, even with the regular-only comparison prices.
eps=B('2.65e-1236')
assert eps<23900000000*conv(min(x[0] for x in d.values()))
assert eps*(B('1.51')/a)**278<B('1.5e-746')
def center(k):
    n=k+1
    ly=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
    hy=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
    base=sum(u/(2*(k-j+1)) for j,u in enumerate(held))
    return amp(k)*((ly.union(hy)+(-1)**k*base)*rho**k+(-1)**k*C0[k].real/429)
for k in range(228,280):
    v=center(k)
    if k==228:assert v<B('-4.30')
    if 229<=k<=277:assert v>16
    if k>=250 and k<=277:
        lo,hi=pairs[k+1]
        assert lo<10**6*v<hi
    if k==278:
        effect=amp(k)*eps
        assert B('23.14394695')<v<B('23.14394697')
        assert B('24.44303')<effect<B('24.44304')
        assert v-effect<-1 and v+effect>47
        znew=226*227*(v-effect)/(277*276)-1
        zprev=226*227*center(276)/(275*274)-1
        r=B(257)/281
        bad=znew-r*zprev
        assert bad<0 and bad**2/(1-r*r)>1400
        print('PASS all other coefficients fixed, center, shift, adverse cost',v.str(12),effect.str(12),(bad**2/(1-r*r)).str(10))
# The next perturbations act on the raw equations, not on the recorded disks.
ctx.dps=100
gain=B(78000)
ratio=B('.016')
total=B(0)
for j in range(2450,21000):
    total+=gain*(B('1.02')-B('.56')*ratio)
    g=1+B('1.474')/(j+32)-B('3e-9')-B('.003501')*ratio
    assert g>1
    ratio=(B('.722')/(j-32)+B('3e-9')+B('.02301')*ratio)/g
    assert 0<ratio<B('.001')
    gain*=g
assert total>B('1.56261e10')
lift=amp(278)*B('1.56261e10')
meanR=conv(mean(0))
assert 429*meanR*(1/a)**706<B('1e-125')
assert lift*meanR>B('30.48')
assert 3*B('4.68e10')*(4+2*18550)*B('2e-125')<B('1.1e-109')
print('PASS full interpolation, guaranteed output shift above', (lift*meanR).str(11))
# Alternative degree-214 witness. The coefficients are fixed integers.
poly=[1950000, 10907, -22815, 18370, 32583, -90634, -19224, 60091, 23658, 26085, -4425, -17445, -4472, -81963, 69205, -89455, -16423, -980, -32436, 14240, -26952, 17570, -1902, -35955, 24173, -39997, -34922, -16428, -48987, 36533, 64358, 270, 64175, -877, -14401, 1878, 31060, 49373, 54502, -68880, 22415, 2687, 13087, -18838, 19020, 38130, 20134, 41266, -54394, 50253, 4415, -22893, 67174, -8374, -39990, -35138, 44716, -30852, 6465, 43733, 14375, -7289, 5350, 25266, 48404, 42878, 52343, 15637, 51684, 21728, -36891, 50470, -51457, -11888, -40640, -21305, -19498, 67338, 33126, 17056, -21468, 35712, 6447, -54145, 47653, -9959, -26646, -28185, 24650, -13293, 4409, 76493, -1162, 46616, 11363, 20820, -10445, 7418, 70935, -25705, -31461, -54294, 51362, -14284, -52929, 26875, -16041, -27073, -57994, -46737, 56377, -14966, -23961, -27071, 1370, 25466, -18497, 23675, 3843, -18352, -27577, 21163, 64259, -5317, 1944, 47154, -30062, 8318, 62488, -4416, 5874, 3117, 32967, 727, 30709, -35248, -73005, 14855, -14722, -12563, 15454, -32171, 42751, 19648, -34046, 5299, 73061, 49338, 21861, 43793, -27219, 91064, -907, 3999, -17518, -41927, 768, -23243, -33485, -6949, -14599, 33663, 30332, 14679, -21645, -45994, -37911, 3798, -2126, 66400, 34225, -2169, -77287, -13211, 9704, -40240, 3377, 31996, -34520, -1852, -41830, -20660, -10758, -43812, -43222, 44796, -23778, 7631, 13186, -35707, 6102, 10553, 61662, -8947, 60713, 11470, -35144, 43016, -22414, -19524, -23569, 51319, -47286, 41011, -17366, 3668, -111831, 9567, -10569, -56658, -29167, 50728, -21331, 44885, -74513]
assert len(poly)==215 and poly[0]==1950000 and sum(abs(c) for c in poly)==8332460
peak=B(0)
for i,v in d.items():
    t=C(B(2*i)/429).exp_pi_i()
    u=C(poly[-1])
    for c in reversed(poly[:-1]):u=u*t+c
    frac=abs(u)*B('1e-1252')/conv(v[0])
    assert frac<B('.986')
    peak=max(peak,frac.upper())
assert B('8.34e-1246')*(1/a)**492<B('1e-466')
assert B('8.34e-1246')*(B('1.22')/a)**492<B('1e-423')
assert lift*B('1.95e-1246')>B('28.10')
assert 3*B('7.01e11')*(4+2*18550)*B('2e-423')<B('2e-406')
print('PASS shorter witness, maximum fraction and shift lower bound',peak.str(10),(lift*B('1.95e-1246')).str(11))
# Dual defect test in the variables of Section 655.
K,L,h=B('3.1e18'),B('3.1e21'),B('3e-1240')
assert 2*K*h<B('2e-1221') and B('.501')*L*(2*K*h)**2/2<B('3e-2421')
for j in [278,279]:
    imp=amp(j)*(K*h*10**0*B('1e-18' if j==278 else '1e-22')+B('3e-2421'))
    assert imp<B('.10')
    print('dual remainder only at',j+1,imp.str(11))
print('PASS terminal, residual, shift and dual error arithmetic')
