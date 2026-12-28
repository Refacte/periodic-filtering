"""One-sided weighted jump and primitive tests. All finite claims use ball comparisons."""
from pathlib import Path
from math import perm, factorial, comb
from flint import ctx,arb as B
from functools import cache
import re
if not __debug__:raise RuntimeError("assertions required")
ctx.dps=110
pi=B.pi()
A=2*pi**2
rho=B(11)/10
E=10**21
Rg=B('0.202895118378028313')
line=next(l for l in Path("endpoint111.log").read_text().splitlines() if "physical log constants K, L" in l)
K,L=[B(l) for l in re.findall(r"\[[^\]]+\]",line)]
b=L-K
assert 4503063779<b<4503063781
co=[]
for i,ln in enumerate(l for l in Path("diag114-34.txt").read_text().splitlines() if l.startswith("amplitudes ")):
    _,s,l,r=ln.split()
    assert int(s)==i
    if 0<i<=10:
        co.append([(-(-1)**i*B(l)-(-1)**z*B(r))*A**i*(1+B(0,'1e-7'))/(pi*b) for z in (0,1)])
assert len(co)==10 and all(x>0 for row in co for x in row)
assert all(v>577 for v in co[0])
@cache
def geo(m):
    n=m+2
    return B('.0485')*(A/Rg)**(m+1)/(Rg*factorial(m)*b*n*B(n).sqrt())
@cache
def C(m):
    return 1+(2*K/b if m%2==0 else 0)+sum(c[m%2]/perm(m,i) for i,c in enumerate(co,1))-geo(m)
def loss(m,j):
    return E/(b*rho**m)*(B(m+1)/250 if j else 1)
@cache
def D(m,j):return C(m)-loss(m,j)
def retain(s):
    return 1-sum(comb(249,l)*s**l for l in range(11))/(1+s)**249
B0=D(249,0)
assert D(249,1).overlaps(B0)
assert B('12.09732')<B0<B('12.09734')
scale=b*perm(249,11)/(factorial(10)*retain(B('.1')))
assert scale>B('2.26658e29') and scale*B0>B('2.74196e30')
print('reference reserve, unit, full',B0.str(8),scale.str(7),(B0*scale).str(7))
assert retain(B('.005813'))/retain(B('.1')) < B('3.14e-7')
assert retain(B('.005063'))/retain(B('.1')) < B('8.1e-8')
print('PASS conditional masses at .005813 and .005063')
for m in range(249,1500):
    for j in [0,1]:assert D(m,j)>1
# For m>=800 the two debits times m are decreasing to zero.
assert A/Rg<100 and B(802)/800<rho
assert 800*(loss(800,1)+geo(800))<1
assert B(800)*251/(800-250)<570
assert 1500*B('11.098')<570*B('1.0058')**(1500-249)
assert B('12.098')<B('1.005')**(1500-249)
assert 1501*B('12.098')<250*B('1.008')**(1500-249)
print('PASS infinite tail margins, 1 + 570/m at 800')
for j,a,active,lo,hi in [(0,1,417,'.00581234','.00581236'),
                          (0,0,404,'.00506248','.00506250'),
                          (1,0,386,'.00823549','.00823551')]:
    def point(m):
        return (((B0-a)/(D(m,j)-a))*(B(m+1)/250 if j else 1))**(B(1)/(m-249))-1
    p=point(active)
    assert B(lo)<p<B(hi)
    rival=max((point(m) for m in range(250,1500) if m!=active),key=lambda x:float(x.upper()))
    assert p>rival and all(p>point(m) for m in range(250,1500) if m!=active)
    print('PASS threshold',j,a,active,p.str(10),'all other modes below',rival.upper().str(10))
# Primitive weight W <= max(1,.017802/u), and needs the singular part only for u<.008236.
s=B('.008236')
e=B(1).exp()
assert B0/(250*e)<B('.017802')
for m in range(249,800):
    v=s
    if m>250 and s*(m-250)>1:v=1/B(m-250)
    assert (m+1)*v*e < D(m,1)*(1+v)**(m-249)
assert 250*4400000000000000000==11*10**20
print('PASS sharp primitive majorant and singular weight, finite portion')
# Against |G^-| <= Q*u^11/11. Integrate exact integer powers to their cutoffs.
def integ(s,d):
    return sum((-1)**(d-j)*comb(d,j)*(1-(1+s)**(j-250))/(250-j) for j in range(d+1))
def alt(s,d):
    x=s/(1+s)
    return (1-sum(comb(250,i)*x**i*(1-x)**(250-i) for i in range(d+1)))/(250*comb(249,d))
s0=B('.1')
for end in (s0,s):
    for deg in (10,11):
        assert integ(end,deg).overlaps(alt(end,deg)) and alt(end,deg)>0
price=250/(11*b)*(integ(s0,11)-integ(s,11)+B('.017802')*integ(s,10))
print('primitive budget for Q',(B0/price).str(9))
assert 0<price*B('2.74e30')<B0
# Discounting the local charge for the sharp signed test.
for m in (249,417):
    assert D(m,0)>1
print('PASS primitive corollary')
