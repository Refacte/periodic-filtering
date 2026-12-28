"""Independent transfer of the stored jets, orientation and analytic budgets.
No project arithmetic imports. Run with assertions and python-flint 0.9.0.
"""
from pathlib import Path
import json
from fractions import Fraction as Q
from math import factorial as fac, prod
from flint import arb as B, acb as C, ctx
if not __debug__:raise RuntimeError("Enable assertions")
ctx.prec=1250
r=B(2)**-24
pi=B.pi()
N=5000
s=B('5.5')/B(N).sqrt()
W=s**222
wt=2600*B(2600).sqrt()
E=10**4*wt*(10000*2+260)*B('1e-229')+10**6*wt*B('1e-225')
assert wt*(10000*2+260)*B('1e-229')<B('4e-220')
assert 250*56*B(56).sqrt()*2*10**5*(B('5.025')/B(56).sqrt())**222<B('1e-27')
assert B(4)**(-496)<W and B(4).log()/10>111/B(5000)
for k in range(15):
    amp=(68*pi).exp()/r**k
    tail=amp*10**26*N*N*B(N).sqrt()*W*2**k/(1-B(2)**(B(k)-B('108.5')))
    alias=amp*((-156*pi).exp()/(1-(-144*pi).exp())+(-209*pi).exp()/(1-(-228*pi).exp()))
    assert tail<B('1.45e-13') and alias<B('1.21e-19') and amp*E<B('1.15e-20')
    assert tail+alias+amp*E<B('1e-11')
print('PASS projection, weighted forcing and alias budgets')
d,f=json.loads(Path('chart125.json').read_text())
tracks=json.loads(Path('proj125.json').read_text())
assert len(tracks)==12 and all(len(t)==15 for t in tracks)
assert len(d)==6 and all(len(v)==16 for v in d) and len(f)==2
for row in f:
    assert len(row)==222 and all(len(v)==16 for v in row)
    assert sum(abs(B(v[0]))*B('.23')**i for i,v in enumerate(row))<1
# Work without scaling. Form exponentials by differentiating and using convolution.
def mul(*vs):
    z=[C(1)]+[C(0)]*14
    for v in vs:z=[sum(z[k]*v[j-k] for k in range(j+1)) for j in range(15)]
    return z
def exp(v):
    z=[C(v[0]).exp()]
    for j in range(1,15):
        z.append(sum(z[j-k]*(k*v[k]) for k in range(1,j+1))/j)
    return z
def decode(v):
    return [B(x)/r**k for k,x in enumerate(v)]
alpha,H,sigma,beta,ell,y=map(decode,d)
assert B('1.88')<sigma[0]<2
assert abs(y[0])<2
assert all(H[j].contains(B(1)/(j+1)) or H[j].overlaps(B(1)/(j+1)) for j in range(16))
hinv=[B(1)]
for n in range(1,16):
    hinv.append(-sum(hinv[n-j]/(j+1) for j in range(1,n+1)))
U=[-t for t in hinv[1:]]
# Exact twelfth roots via the basis (sqrt(3)+i)/2.
zeta=C(B(3).sqrt()/2,B('.5'))
cf=[]
for k in range(15):
    v=[C(B(w[k][0]),B(w[k][1])) for w in tracks]
    z=sum((v[j]-v[j+6])*zeta**j for j in range(6))*(68*pi).exp()/12/r**k
    cf.append(z+C(B(0,'1e-11'),B(0,'1e-11')))
    y[k]+=B(0,'1e-95')/r**k
assert cf[0].overlaps(C(B('.1060943454443164712792','7e-23'),B('.0260907204060988287429','7e-23')))
A=2*pi*pi
cp=[v.conjugate() for v in cf]
jpi=C(0,pi)
# Split the left endpoint into a direct term and the mean derivative product.
g1=mul(H,cp,exp([A*(sigma[j]-U[j])+jpi*y[j] for j in range(15)]))
g2=mul(H,cp,cf,exp([A*(sigma[j]-U[j]) for j in range(15)]))
g3=mul(H,cf,exp([A*U[j]-jpi*y[j] for j in range(15)]))
F=2*(fac(246)//fac(236))
b=B("4503064022.2138559861","6e-11")-B("241.725963176696733517","1e-17")
assert B("4503063780.489",".004").contains(b)
for parity in (0,1):
    Qs=[];as_=[]
    for j in range(15):
        c=((-1)**(j+1)*(g1[j]+jpi*g2[j]).imag+(-1)**parity*g3[j].imag)/2
        assert c>0
        if j<11:continue
        p=A**j*c/pi
        Qs.append(p/fac(j-1));as_.append(p/(b*F))
        print('parity',parity,'j',j,'q',Qs[-1].str(8),'a',as_[-1].str(9))
    assert all(6*10**28<q/10**k<10**29 for k,q in enumerate(Qs))
    assert 37<as_[0]<38 and B('5340.947')<as_[1]<B('5340.949')
    assert as_[2]<740000 and as_[3]<10**8
    assert B('6.3263e28')<Qs[0]<B('6.3265e28')
    assert B('8.1257e29')<Qs[1]<B('8.1259e29')
print('PASS unscaled convolution, paired transform and two endpoint orientations')
# The analytic estimates in JetReview126.
a=B('.957505','.000005')
h=a.tanh()
v=a.sinh();g=a.cosh();D=a*g-v
J=a*v+(2+h)*D
K=a*g+(2+h)*a*v-v
d0=(2+h)*(K-4*a*v)+J-4*D
assert abs(d0)>2
assert B('1.24')*B('0.00005')<B('.001')
assert B('.01')*B('1e-14')/8*B('.9')*10**22>1000
assert 10**28*(2*Q(200,10**50)**2/(1-Q(200,10**50))+32*Q(12800,10**50-12800))<1
assert 200*10**3000*fac(61)*3**61<10**3120
assert B(4)*10**5*100*12*B('1e-11')*B('1.0001')<B('.005')
assert Q(4,10**25)*2*400*50*8*Q(1,2)**30<Q(1,10**23)
assert 10**45>2**135
print('PASS pencil, majorant and central nonlinear budgets')

# New two-sided analytic construction. m=10^130 n, rho=10^-5/m.
# Verify small state, spatial Schwarz ratio, and comparisons at the real cut.
from math import isqrt
D=10**50
m0=10**130
assert (8*D*10**12)**2*1004<m0
assert 10**3120 * m0**2 *10**400 <m0**30
assert Q(207,1000)*Q(25,4)**60 * 241 *Q(2*1000,7)<10**55
assert 10**60*10**25<10**135
assert 12*1000-130*3>11000 and 12*2-2>=20
assert 4**120>10**65 and m0//20>120*1002
J=2450
assert J-3-2*((B('2.1')*J).log()+pi)>B('.988')*J
assert B('.995')*B('.988')*B('1.02')**2>1
assert B('1.02')/B(J).sqrt()<B('.021')
state=5*B('1e-25')*(B('5.1')/B(J).sqrt())**61 * J*B(J).sqrt()*(1+B(J)/28)
print('real terminal defect',state.str(9))
assert state<B('1e-76')
end=(B('.021')/B('.23'))**61+B('.207')*(B('.021')/B('.04'))**222
print('real chart comparison',end.str(9))
assert end<B('1e-60')
assert B('3')*(end+B('1e-67')+B('1e-65')+B('1e-120'))<B('1e-58')
assert B('1.4e10')*(B('4e-48')+B('1e-58'))/(1-B('1e-9'))<B('6e-38')
assert 15*138+350==2420
assert 2440-3*820<0 and 2420+20-2*1250<0
print('PASS 1e-820 excursion radius and 1e-1250 density derivative radius')
