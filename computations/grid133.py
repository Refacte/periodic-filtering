"""Audit the last grid with Gaussian integers. No FLINT calls or code imports from the solver.
Run from the computations directory, with adjacent circle132 directory. mpmath proposes one root only.
See GridAudit133.md for the arithmetic proof and the assumptions on the observed equations."""
from pathlib import Path
import re,json,hashlib,math
from fractions import Fraction as F
from math import isqrt,factorial
import mpmath as mp
assert __debug__
N=429
J,M=2450,21000
A0=226*227
rho=F('6381510e-12')
u=rho*4096
B=5000
Q=1<<B
one=(Q,0)
def mul(z,w):
    a,b=z
    x,y=w
    return (a*x-b*y)>>B,(b*x+a*y)>>B
def norm2(z):
    return z[0]**2+z[1]**2
def power(z,l):
    v=one
    for j in range(l):
        v=mul(v,z)
        assert norm2(v)<(Q+10**6)**2
    return v
def logg(t):
    v=(0,0)
    for n in range(300,0,-1):
        x,y=mul(t,v)
        v=x+Q//(2*n),y
    return v
def atan(k):
    x=sum(F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(30))
    return x,x+F(1,61*k**61)
p5,r5=atan(5)
p239,r239=atan(239)
pl=F('3.141592653589793238462643383279')
pu=pl+F('1e-30')
assert pl<16*p5-4*r239<16*r5-4*p239<pu
al,au=2*pl**2,2*pu**2
assert au<F('19.7393')
b0,b1=F('4503063780.4878927994'),F('4503063780.4878928194')
assert b0>4503063779
with mp.workprec(B+100):
    # Proposal only. This power and rectangular test is deterministic.
    w=(int(Q*mp.cos(2*mp.pi/N)),int(Q*mp.sin(2*mp.pi/N)))
assert abs(w[0]*10000-9999*Q)<2*Q and abs(w[1]*10000-146*Q)<2*Q
assert norm2(w)<=(Q+4)**2
a,b=power(w,N)
assert (a-Q)**2+b*b<(10**4)**2
assert (2**60)*10**1480<Q
assert F(2)*rho**300/(1-rho)<F(1,Q)
print('PASS unique Fourier root, power residual, log series tail and Machin bounds')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
base=Path('circle132')
entries=[json.loads(l) for l in (base/'runs.jsonl').read_text().splitlines()]
assert len(entries)==215
D={}
def parse(label,line):
    m=re.fullmatch(label+r' upper bound \[(\S+) \+/- (\S+)\]',line)
    a,b=map(F,m.groups())
    assert 0<b<a and a+b<F('1e-1298')
    return a+b
for row in entries:
    i=row['i']
    assert type(i)==int and i not in D and row['ok'] is True and row['exit']==0
    assert re.fullmatch(fr'trial-{i}-\d+\.txt',row['file'])
    p=base/row['file']
    assert row['sha']==digest(p)
    lines=p.read_text('ascii').splitlines()
    assert len(lines)==6 and lines[-1]==f'PASS validated node {i}'
    pos=lines[1].split()
    assert pos[:2]==['position','refined']
    j,x,s,y,t=map(int,pos[2:])
    assert j==i and -B<=s<=0 and -B<=t<=0
    Y=x<<(s+B),y<<(t+B)
    assert norm2(Y)<4*Q*Q and (Y[1]==0)==(i==0)
    T,R,G=[parse(label,line) for label,line in zip(['terminal','incoming','fold'],lines[2:5])]
    D[i]=Y,R,T,G
assert sorted(D)==list(range(215))
assert len(set(v[0] for v in D.values()))==215
def average(L):
    return (2*sum(L)-L[0])/N
charges=[[D[i][j]*rate for i in range(215)] for j,rate in enumerate([0,23900000000,11500000,4]) if j]
pr=[sum(l) for l in zip(*charges)]
mean=average(pr)
assert mean<F('3.10685e-1355')
print('PASS 215 exact nodes and mean < 3.10685e-1355')
v=[]
q=one
for i in range(215):
    t=tuple(c*rho.numerator//rho.denominator for c in q)
    v.append(mul(D[i][0],logg(t)))
    q=mul(q,w)
def dft(k,negative=True):
    p=power(w,k)
    # Pair i with N-i by direct multiplication.
    if negative:p=(p[0],-p[1])
    a=one
    u=v[0][0]
    for data in v[1:]:
        a=mul(a,p)
        u+=2*mul(a,data)[0]
    return F(u,N*Q)
def sector(k):
    return F(M,J)**(k+5)*2*M*(F('1.155')**2/(M*F('.03083')**2))**1001*18*88008/F('.81')
def alias(k):
    return sum(F(C)/(F(g)**k*((F(g)/u)**N-1)) for C,g in [('1e-45','1.62'),('8e-133','1.22'),('9e-220','.977')])
def scale(k):
    return al**k/(A0*b1*factorial(k-3)),au**k/(A0*b0*factorial(k-3))
held=4096**62*rho**429/(1-rho**429)
assert held<F('1e-2004')
def sqrt_bounds(n):
    q=isqrt(n*10**64)
    return F(q,10**32),F(q+1,10**32)
def gauge(n):
    sl,su=sqrt_bounds(n)
    return F('.15060864')/(n*su*F('.20290')**n),F('.15443108733')/(n*sl*F('.202895118378028313')**n)
# All signs and charges use rationals below. Round to 10^-15 before combining to
# keep denominators small. The approximation is always from the exterior.
def down(x,a=10**15):return F((x.numerator*a)//x.denominator,a)
def up(x,a=10**15):return -down(-x,a)
X={};A={};U={}
for k in range(228,309):
    n=k+1
    lo,hi=scale(k)
    p,q=gauge(n)
    t=(-1)**k*dft(k)/rho**k
    h=F(1,10**1480)/rho**k+held
    U[k]=down(min(lo,hi) * (p+t-h) if p+t-h>=0 else hi*(p+t-h)),up(max(lo*(q+t+h),hi*(q+t+h)))
    r=up(hi*4096**k*sector(k))
    a=up(hi*4096**k*alias(k))
    b=up(hi*mean/rho**k)
    X[n]=U[k][0]-r-a-b,U[k][1]+r+a+b
    A[k]=(r,a,b)
    if k>=306:
        print('n',n,'interval x1e8',int(down(X[n][0],10**8)*10**8),int(up(X[n][1],10**8)*10**8),'charges x1e10',*(int(up(g,10**10)*10**10) for g in A[k]))
assert X[229][1]<F('-4.30') and X[230][0]>F('16.88')
assert all(X[n][0]>0 for n in range(230,309))
assert F('20.32638')<X[307][0]<X[307][1]<F('20.32643')
assert F('20.06600')<X[308][0]<X[308][1]<F('20.44249')
assert X[309][0]<0<X[309][1]
assert A[307][2]<F('.188241') and A[308][0]<F('.001244') and A[308][1]<F('.0000383')
def g(k,x):return A0*x/((k-1)*(k-2))
def ratio(k):return F(k-21,k+3)
def diff(k):
    e=ratio(k)
    n=g(k,X[k+1][0])-e*g(k-2,X[k-1][1])
    assert n>0
    return n/F('1.000001')-1+e
m,k=min((diff(k),k) for k in range(252,308))
assert k==307 and m>F('.47027')
print('PASS exact signs, minimum centered lower margin >',down(m,10**8),'at k',k)
table=Path('../lean/endpoints132/Readings132.lean').read_text(encoding='utf-8')
tab=[(int(a),int(b)) for a,b in re.findall(r'\((-?\d+), (-?\d+)\)',table.split('def lo')[0])]
assert len(tab)==80
assert all(a<=X[n][0]*10**6 and b>=X[n][1]*10**6 for n,(a,b) in enumerate(tab,229))
print('PASS containment in all 80 Lean table rows')
k=308
gate=F(307*306,A0)*(1+ratio(k)*(g(k-2,X[307][1])-1))
assert gate<F('19.14636')
l,hi=scale(k)
expenses=[(l*average(arr)/rho**k,hi*average(arr)/rho**k) for arr in charges]
print('309 price decomposition x1e10',*[int(up(hi,10**10)*10**10) for lo,hi in expenses])
print('309 prices x1e10 lower',*[int(down(lo,10**10)*10**10) for lo,hi in expenses])
print('309 interval excluding errors (x1e9)',int(U[308][0]*10**9),int(up(U[308][1],10**9)*10**9))
print('309 minimum displacement at cost cap 1e-1356',down(l*F('1e-1356')/rho**308,10**6))
print('minimum, maximum regular bound x1e1370',int(min(charges[0])*10**1370/23900000000),int(max(charges[0])*10**1370/23900000000))
print('all PASS')
