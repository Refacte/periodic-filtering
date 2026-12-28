"""T289-291 audit and extremal comparison for the actual data.
No site trajectories or proof assistant calls. Use assertions enabled.
"""
from flint import arb as B, acb as C,ctx
from evidence129 import P, audit, price, Q
from math import factorial as fact
from hashlib import sha256
import gzip,json,io,contextlib
assert __debug__
def bridge(short):
    s=P("bridge129.py").read_bytes()
    assert sha256(s).hexdigest()=='bfbde71637d3299f121488e1f287fe3d8d89d1bba780cadbf289458e582f54b7'
    s=s.decode()
    if short:
        s=s.replace('19000','18500').replace('1.17','1.19').replace('2.12','2.126').replace('4.26','4.29')
        s=s.replace('.02398','.023965')
        s=s.replace("assert max(initial(u),u/B('.74'))<B(h)**2*(j-q)", """hh=x/(1-x)
    assert hh/(1-(-hh*(j-q)).exp()) < B('.02396')**2
    assert hh/B('.74') < B('.02396')**2
    if j==N: assert hh/B('.74') < B('.01982')**2""")
    ns={}
    with contextlib.redirect_stdout(io.StringIO()):exec(s,ns)
    def tiny(k,s): assert ns[k]<B(s),(k,ns[k],s)
    for k,u,v in [('disp','30.4','30.14'),('small','19.04','19.06'),
            ('G','4.43e13','1.92e13'),('H','7e-105','2.76e-105'),('comp','5.31e-61','5.31e-61'),
            ('o','1.97e-63','5.36e-63'),('term','5.77e-61','6.58e-61'),('fold','5e-80','5e-80'),
            ('cap','2.02e-55','4.70e-55'),('e','2.07e-144','2.07e-144'),('g0','3.69e14','3.69e14')]:
        tiny(k,v if short else u)
    assert ns['mx']*B('1.5e10')<B('1e-37')
    print("auxiliary",ns["N"],"projected",ns["cap"].str(10))
bridge(False)
bridge(True)
# Arithmetic for the remote estimate through one further index.
assert 1000-273-33==694 and 694*(21000-600)>21000*600
assert 320-273-33==14 and 14*(2450-10)>24500 and 273+1<312
assert 2*274*15*100<10200*81
assert 2*270*15*100==10000*81
raw=gzip.decompress(P('jets118.gz').read_bytes())
assert sha256(raw).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
last=json.loads(raw)[-1]
assert last[0]==0
ctx.prec=340
poly=[B(u).mid()*2**(18*i) for i,u in enumerate(last[1])]
del raw
assert len(poly)==63
d=audit(P('circle129'),mutate=False)
ctx.dps=1640
def ball(q):return B(q.numerator)/q.denominator
R=B(117)/100
r=B('6381510e-12')
a=r*4096
n=429
Y=[]
for i,(*_,(u,v)) in d.items():
    z=r*C(B(2*i)/n).exp_pi_i()
    t=poly[-1]
    for c in reversed(poly[:-1]): t=t*z+c
    y=C(ball(u),ball(v))
    Y.append(-(1-z).log()*(y-t)/(2*z))
Y=Y+[z.conjugate() for z in Y[:0:-1]]
c=C.dft(Y)
assert all(v.imag.contains(0) for v in c)
scaled=[abs(v)*(R/a)**j/n for j,v in enumerate(c)]
print('sum',sum(scaled).str(13),'peak order',max(range(n),key=lambda i:scaled[i].upper()))
assert sum(scaled)<B('2.215e-80')
assert sum(abs(v)*B(4096)**(-i) for i,v in enumerate(poly))<2
assert B(4096)**62*r**n/(1-r**n)<B('1e-2004')
E=[price(v) for v in d.values()]
eps=ball((2*sum(E)-E[0])/n)
assert eps<B('1.098e-1208')
assert eps*sum((R/a)**j for j in range(n))<B('1e-500')
assert B('2.215e-80')+B('1e-500')<B('1.2e-25')*B('2.02e-55')
assert (a/B('1.033'))**n<B('1e-670')
assert (1-B('1.2e-25'))*(1-B('1e-670'))>1-B('2e-25')
print('PASS Fourier center and arbitrary noise interpolants, held term, null factors')
# Independent sign extraction. Keep the degree-62 contribution exactly in each slot.
A=2*B.pi()**2
norm=B('4503063780.4878928094','1e-8')
def charge(k):
    f=A**k/(fact(k-3)*226*227*norm)
    W=f*4096**k
    # Theorem 289. The one-slot L bound is used for the output only.
    eta=(B(21000)/2450)**(k+5)*42000*(B('1.155')/(B('.02678')*B(21000).sqrt()))**2002
    assert 9*eta<B('1e-56') and 18*eta*B('1.02e13')<B('1e-600')
    cutoff=18*88008*eta*W/B('.81')
    measured=W*eps/a**k
    def alias(g,cap):
        t=B(g)
        return W*B(cap)*(a/t)**429/(t**k*(1-(a/t)**429))
    first=alias('1.17','2.02e-55')
    diff=alias('1.033','1e-112')
    second=alias('1.19','4.70e-55')
    return W,measured,first,diff,second,cutoff
for k in range(228,274):
    W,meas,fee,r2,short,remote=charge(k)
    if k==273:
        assert short<B('.020') and r2<B('1e-14') and remote<B('15.36')
        print("fixed 274",short.str(8),remote.str(8))
        continue
    j=k+1
    lo=B('.15060864')/(j*B(j).sqrt()*B('.20290')**j)
    hi=B('.15443108733')/(j*B(j).sqrt()*B('.202895118378028313')**j)
    held=sum(u/(2*(k-l+1)) for l,u in enumerate(poly))
    center=W*((lo.union(hi)+(-1)**k*held)/B(4096)**k+(-1)**k*c[k].real/(n*a**k))
    full=center+B(0,meas+fee*1000/202+r2+remote)
    if j==229: assert full<B('-4.30')
    elif j==230: assert full>B('16.88')
    elif j<=261: assert full>B('24.52')
    elif j<=271: assert full>20
    elif j==272: assert full>B('19.9663')
    else:
        assert B('24.0969')<center<B('24.097')
        assert B('47323')<meas<B('47324')
        assert fee<B('4.544') and short<B('.000074') and remote<B('.005983')
        assert r2<B('2e-19')
        lower=(1-B('2e-25'))*(meas+fee+r2)
        assert center+remote-lower<-47000 and center-remote+lower>47000
        print("273 center, measured, split alias, shorter alias, replacement",*[v.str(11) for v in (center,meas,fee,short,remote)])
        # Even individual raw channels can saturate the order regardless of alias control.
        for i,w in [(0,23900000000),(1,11500000),(2,4)]:
            v=[s[i] for s in d.values()]
            L=W*ball((2*sum(v)-v[0])/429)/a**k
            print('273 component',i,(L*w).str(9),'unit price',L.str(9))
        assert W/a**k<B('4.312e1212')
        assert center-short-r2-remote-W/a**k*B('5.58e-1212')>B('.03')
print('PASS independent exact held addition and signed interval through order 272')

# The exact finite station equations tested with a translated clock or
# a distributed change of prescribed position. No claim about a second root.
ctx.dps=90
D=B(21000)
s0=B(8000)
j=272
amp=charge(j)[0]/a**j
assert B('107.78')<amp*B('5e-1211')/2<B('107.79')
assert B('86.22')<amp*B('4e-1211')/2<B('86.24')
assert B('5e-1211')*(B('1.17')/a)**j<B('1e-750')
assert B('1.5')/(1-B('.001'))<2
assert B('9.38e-1221')<ball(min(x[0] for x in d.values()))
h=r/(1-r)
assert h*(D+32)<B('.135')
assert B('1.1')*s0/(s0-32)<B('1.11')
q=B('1.11')/s0
assert q.sqrt()<B('.0118')
assert B('1.11')**3*B('.27').exp() < (B('1.36')*(1-2*q))**2
assert B('.207')/B('.04')*B('.68')+B('12e-12')*D*D.sqrt()<B('3.53')
assert B('3.53')*B('1.4')<5
# Raw delayed block entries using e^(|alpha|(|T|+|w|))<3.1
assert 2-B('.9575').tanh()+B('.002')+B('.054')<B('1.4')
assert B('.9575').tanh()+B('.002')+2+B('.054')<3
assert B('.03')*(B('.9565')*4).exp()>1
assert B('1.108').exp()<B('3.1')
assert B('.03')*(1+3+1)*B('3.1')<B('1.4') # integral derivatives
S=2*(D**2*D.sqrt()-s0**2*s0.sqrt())/5
assert S>B('2.32e10')
assert 5*B('4e-1211')/S<B('8.63e-1221')
# Critical leading pair has absolute sum >3. The difference from the
# nominal linear term includes variation of the first coefficients.
tail=(B('.207')-3*B('.04'))*(B('.0118')/B('.04'))**2
change=B('.207')/B('.04')*(r/(B('.007')-r))*B('.0118')
motion=B('2.23')*32*B('.68')/(s0*s0.sqrt())
assert tail+change+motion+B('3e-12')<B('.009')
assert B('2.23')*B('.0118')+B('.009')<B('.054')
assert B('3.53')*B('4e-1211')/(s0*s0.sqrt()) < B('3e-1216')
print('PASS prescribed-clock and distributed residual tests',S.str(10))
