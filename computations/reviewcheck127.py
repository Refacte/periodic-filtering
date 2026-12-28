"""Independent threshold powers, integral recurrences and witness directions."""
from flint import arb as B, acb, ctx
from pathlib import Path
from math import perm, factorial
import contextlib,io,re
if not __debug__:raise RuntimeError
with contextlib.redirect_stdout(io.StringIO()):
    import cone126 as old
ctx.dps=144
x=B(1); y=B(3,'1e-70')
dif=[abs((x/y).mid()-x/y.mid()),abs(y.exp().mid()-y.mid().exp()),abs((acb(x)/acb(y)).real.mid()-x/y.mid())]
assert min(dif)>B('1e-81') and max(dif)<B('1e-77')
print('144 digit countertest',*[e.str(6) for e in dif])
ctx.dps=210
b=old.b
R=B(11)/10
C=old.C
def price(i,p):
    return B(44)*10**17*(i+1)/R**(i+1)/b if p else B(10)**21/R**i/b
def D(i,p):return C(i)-price(i,p)
ref=D(249,0)
for p,a,m,lo,hi,rival in [(0,1,417,'.00581234','.00581236','.005812324'),
                           (0,0,404,'.00506248','.00506250','.005062411'),
                           (1,0,386,'.00823549','.00823551','.008235458')]:
    for i in range(250,1500):
        def ok(u):
            return (1+B(u))**(i-249)*(D(i,p)-a)-(ref-a)*(B(i+1)/250 if p else 1)
        if i==m:assert ok(lo)<0<ok(hi)
        else:assert ok(rival)>0
    print('PASS unique crossing by powers',p,a,m)
def inte(s,i,t):
    # integration by parts at fixed endpoint t
    j=i-s
    v=(1-(1+t)**(-j))/j
    for k in range(1,s+1):
        v=(k*v-t**k*(1+t)**(-j-k))/(j+k)
    return v
h=B('.008236')
coef=250/(11*b)*(inte(11,250,R-1)-inte(11,250,h)+B('.017802')*inte(10,250,h))
assert ref/coef>B('2.7475e30')
print('PASS primitive budget',(ref/coef).str(10))
d={}
for l in Path('signs122.log').read_text().splitlines():
    if not l.startswith('both '):continue
    m=int(l.split()[1])-2
    a,v=map(B,re.findall(r'\[[^\]]+\]',l))
    assert a.overlaps(v)
    if m<=242:
        trial=v*226*227/(m*(m-1))-C(m)
        assert trial.overlaps(old.d[m])
        d[m]=trial.union(old.d[m])
for l in Path('native125.log').read_text().rsplit('Fourier bound in units 1e-1120 6.33',1)[1].splitlines():
    if ' X ' in l and l.split()[0].isdigit():
        m=int(l.split()[0])-2
        if 243<=m<=248:
            lower,upper=map(B,re.findall(r'\[[^\]]+\]',l.rsplit(' d ',1)[1]))
            d[m]=lower.union(upper)
assert set(d)==set(range(227,249))
for p,k,Q,M,m,z,H in [
 (0,0,'42.55','42.60',281,'1.090668252','6.280058001'),
 (0,4,'1165','1166',273,'1.062844818','17.437005645'),
 (1,0,'42.09','42.12',281,'1.082296901','6.743440774'),
 (1,4,'882.6','883.45',273,'1.056222562','18.923721562')]:
    def U(i):return B(10)**(30+k)*inte(10+k+p,i+p,R-1)/b*(B(i+1)/11 if p else 1)
    for i in range(227,601):
        assert price(i,p).overlaps(old.loss(i,p)) and U(i).overlaps(old.U(i,k,p))
        if i>(316 if k else 325):assert D(i,p)>B(Q)*U(i)
    A,B0=('1.078','.0275') if p else ('1.09','.0245')
    # price both parities and the bad mode, without vector constructors
    e=sum(((d[i]-B(B0)*B(A)**((i-228)//2)*price(i,p))/price(i,p))**2 for i in range(228,249,2))
    for i in (*range(227,248,2),m):
        value=(d[i] if i<m else -C(i))
        e+=((value+B(M)*U(i)-B(H)*B(z)**((i-227)//2)*price(i,p))/price(i,p))**2
    assert e<B('.9998' if p else '.9995')
    print('PASS paired cost',p,k,m,e.upper().str(10))
# A positive model for the older, accurate data only.
def model(i):return B('.7354')*B('.95')**(i-247)
for start in (227,233,239):
    v=sum((d[i]-model(i))**2 for i in range(start,248)).sqrt()
    print('residual model 247 from',start,v.str(7))
assert sum((d[i]-model(i))**2 for i in range(227,248))<B('.5')**2