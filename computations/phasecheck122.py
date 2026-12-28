"""Numerical inequalities for the right subarc, and spot checks on Sections 644-649.
Run from the edition root with python -B phasecheck122.py. No cached nodal input
enters the proof of the subarc estimates. The last block checks the three earlier
printed estimates using their certified endpoints as input.
"""
from flint import arb as B, acb as C, ctx
from pathlib import Path
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("enable assertions")
ctx.prec = 210
M,J,n = 21000,2450,50000000
H,h0 = B('.000006382'),B('.000006381')
rho = B('6381510e-12')
A = B('.0000064')
assert B('.089')/(1-A/B('.0015'))<B('.090') and B('.131')/(1-A/B('.003'))<B('.15')
R0 = B('.00082')
amin = B('2.33e-8')
W0 = B('.02375')
G = B('4.68e10')
u = B('1e-5')
c = B('2.4')
r = B(2)**-12
# Both arcs are anchored at positive real mesh by their angular intervals.
logtail = rho**2/(2*(1-rho))
assert h0 < rho-logtail and rho+logtail < H < A < r
for j,a in [(106,'1.167e-7'),(107,'2.33e-8')]:
    angle=2*B.pi()*j/429
    assert angle < B.pi()/2
    assert rho*angle.cos()-logtail > B(a)
x0 = amin*M-32*H
assert x0 > B('.00028') and 1-(-x0).exp() > H
assert 3+2*((2/h0).log()**2+B.pi()**2).sqrt() < 30
assert 2*H/x0.expm1() < B('.046')
assert (M+32)*H < B('.135')
assert -2*(1-R0).log()/(1-2*H)+2*H/(1-2*H) < B('.002')
assert 2*H*W0**2/(1-2*W0**2) < amin
print("PASS time, signs and two arcs")
# Refine only the state slack of the Section 626 transfer.
X = B('.013')*A+B('.0001')/J
assert B('.024')*(B('1.02')*A+B(12)/(J*J))*B('.51') < X
assert B('.02')*A+B('2.23')*X+B('1e-10') < B('.052')*A+B('1e-7')
assert B('3e-11')+B('1e-40')/J < B('1e-10')
d = B('1.24')*A
L = (B('4.4')+B('41.4')*B('1.002'))*d*d/(2*(B('.05')-d))
S = B('22.5')*B('1.002')*(B('.02')*A+B('1e-10'))
S += B('4.6')*(B('.052')*A+B('1e-7'))+B('1.4')*X
extra = (B('.48')*d+B('1.1')*(L+S))/B('.99')
assert extra < u
print("PASS transfer excess over critical bound",extra.str(8))
# Check remote disk, arbitrary real-site bridges, and switch costs.
join = 100000
def run(j,aa,p):
    a=B(aa)
    switch = (j==106)
    cut = 950000 if switch else 968000
    L = 4001 if switch else 2001
    b = B('.0179' if switch else '.0259')
    W2 = H/(n*a-32*H).expm1()
    assert W2 < B('.00171')**2
    assert (H+W2)*B('1.003') < B('.00001')
    assert (-2*(1-B('.00001')).log()+2*H)/(1-2*H) < B('.00004')
    half=(L+1)//2
    k=(1+u+c*W2)*(-half*(a-B('.00004')*H)).exp()
    assert k < B('.999996') and 400000+B('1e11')*k < B('1e11')
    lim = B('.0074' if switch else '.0171')
    assert 100/(1-lim/b) < 200000
    assert 4*B('.15')*(lim/B('.026'))**642 < B('1e-20')
    if switch:
        assert 4*B('.090')*(lim/B('.018'))**642 < B('1e-20')
    total=B(0)
    gain=B(1)
    hi=M
    trans=B(0)
    count=0
    while hi<n:
        lo=hi
        hi=min(cut if lo<cut else n,lo+(50 if lo<cut else lo//100))
        m=hi-lo
        count+=1
        assert m>=1
        if hi<=cut:
            t=H*(hi+32)/2
            assert 0<t<B.pi()
            s2=t/((lo-32)*t.sin())
        else:
            assert lo>=cut
            s2=H/(a*lo-32*H).expm1()
        assert s2<lim**2
        gain*=(m*(u+c*s2)).exp()
        if not switch or lo<join:
            assert not switch or hi<=join
            total+=400000*m*gain*(s2/B('.0259')**2)**1001
        else:
            if lo==join:
                assert hi>=join+1
                trans=4*B('.090')*gain*(s2/B('.018')**2)**1001
                total+=trans
            total+=400000*m*gain*(s2/b**2)**half
    if switch:
        assert 0 < trans < B('1e-1500')
    total+=B('1e11')*gain*(W2/b**2)**half
    assert G*total<B('1e-12') and 3*G*total<B(10)**(-p)
    print("PASS arc",j,"blocks",count,"gain k",k.str(10),"bridge product",gain.str(7),
          "physical", (3*G*total).str(8),"< 10^-"+str(p))
run(106,'1.167e-7',1130)
run(107,'2.33e-8',341)
# Independent constants in the older proof.
H1=B('.000150012')
for g,p in [(6,38),(12,78),(45,824),(47,854),(50,897),(138,1864),(150,1979)]:
    a=B(g)*B('1e-6')-B('1.2e-8')
    lead = 19200 if g==6 else 0
    k=B('1.002')*(-1001*(a-B('.002')*H1)).exp()
    assert k < B('.997') and 400000+200000000*k < 200000000
    W=(H1/(a*(M+lead)-32*H1).expm1()).sqrt()
    assert W < W0
    if lead:
        # Direct geometric sum in place of the older coarse factor.
        d=B('1.002')
        e=B('2e8')*(W/B('.0259'))**2002*d**lead
        e+=400000*(W0/B('.0259'))**2002*(d**lead-1)/(d-1)
    else:
        e=B('2e8')*(W/B('.0259'))**2002
    assert 3*G*e < B(10)**(-p)
assert B('1e-9')+3*B('1e-78')*B('1.5e10')/B('.005') < B('2e-9')
print('PASS seven original caps and terminal variation')
ctx.dps=1100
def decimal(t):
    center,rad=map(Q,t[1:-1].split(' +/- '))
    assert 0<rad<Q('1e-838')
    return B(center.numerator)/center.denominator+B(0,B(rad.numerator)/rad.denominator)
def read(key,node):
    return C(values[node,key,'real'],values[node,key,'imag'] if node==224 else 0)
values={}
for line in Path('station121.log').read_text().splitlines():
    if line.startswith('PASS node '):
        node=int(line.split()[2])
    if line.startswith('endpoint '):
        _,key,part,t=line.split(' ',3)
        assert (node,key,part) not in values
        values[node,key,part]=decimal(t)
old=[decimal(t[9:]) for t in Path('shoot120.log').read_text().splitlines() if t.startswith('endpoint ')]
assert len(old)==2
for idx,lo,hi,key in [(0,'-4.130','-4.129','A2450'),(1,'-3.086','-3.085','T2450')]:
    change=10**85*(read(key,0).real-old[idx])
    assert B(lo)<change<B(hi)
# Match the actual dyadic extraction, then evaluate by direct powers at exp(i theta).
import gzip,json
from hashlib import sha256
src=gzip.decompress(Path('jets118.gz').read_bytes())
assert sha256(src).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
raw=json.loads(src)[-1]
assert raw[0]==0 and len(raw[1])==63
ctx.prec=340
y=[B(t).mid()*2**(18*i) for i,t in enumerate(raw[1])]
ctx.dps=1100
for j,x,w in [(0,'4.42735088198','0'),(224,'4.42734212667','.00004401223'),(1792,'4.42712088109','0')]:
    z=B('.00015')*C(0,2*B.pi()*j/3584).exp()
    trial=sum(t*z**i for i,t in enumerate(y))
    err=abs(10**80*(read('Y',j)-trial)-C(B(x),B(w)))
    assert err<B('1e-10')
    print('PASS displacement',j,'complex absolute error',err.str(6))
print('PASS both real terminal differences')
