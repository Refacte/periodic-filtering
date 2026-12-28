from flint import arb as B,acb as C,ctx
from pathlib import Path
import json,gzip
from fractions import Fraction as Q
from math import factorial,perm,comb
if not __debug__:raise RuntimeError
ctx.prec=340
rows=json.loads(gzip.decompress(Path('jets118.gz').read_bytes()))
assert [r[0] for r in rows]==list(range(2450,-1,-1))
def lim(r):
    v=sum(abs(B(x).mid())*(B(6381510)*2**18/10**12)**j for j,x in enumerate(r) if j)
    b=B(r[0]).mid()
    return b,v
L=[tuple(lim(v) for v in r[1:3]) for r in reversed(rows)]


for (b,e),(t,f) in L[1:]:
    assert abs(b)+e<B(".773") and abs(t)+f<B(".624")
assert abs(L[0][0][0])+L[0][0][1]<2
assert abs(L[0][1][0])+L[0][1][1]<B('.881')
for (v,w),target in zip(L[1],["-.77236","-.62298"]):assert abs(v-B(target))+w<B(".00002")
assert abs(L[0][1][0]-B(".88048"))+L[0][1][1]<B(".00001")
coef=[B(x).mid()*B(2)**(18*j) for j,x in enumerate(rows[-1][1])]
assert all(x.is_exact() for x in coef)
print('PASS held polynomial boxes')
import csv
ctx.dps=1320
r=B('6381510e-12')
F=[]
for j,(idx,x,a,y,b) in enumerate(csv.reader(Path('positions124.csv').read_text().splitlines()[1:])):
    assert int(idx)==j
    Y=C(B(x)*B(2)**int(a),B(y)*B(2)**int(b))
    assert Y.is_exact()
    w=C(0,2*B.pi()*j/429).exp()
    z=w*r
    u=coef[-1]
    for v in reversed(coef[:-1]):u=u*z+v
    F.append((w.conjugate(),(1-z).log()*(u-Y)/(2*z)))
assert len(F)==215
Cstar=3*560*(4+2*18550)
assert 77*10**6*3000+88008*3*Cstar+5+Q('3.1e18')*Q('3e-16')<Q('1.8e13')
err={}
for j in [27,30,34,38,39,40]:
    a=B('1e-57')
    for p in (195,349,640,1176,1176):
        h=10**(B(j)-p)
        t=B('1.6e21')*a**2
        a=t+B('3.1e18')*h
        assert a<B('1e-57')
    err[j]=t+B('1.8e13')*h
    print('Residual exponent',j,'stripped error',err[j].str(9))
for n in range(251,256):
    k=n-1
    fac=(2*B.pi()**2)**k/(factorial(k-3)*226*227*B('4503063780.4878928094','1e-8'))
    w=(-1)**k*((F[0][1].real+2*sum((u**k*v).real for u,v in F[1:]))/(429*r**k)+sum(v/(n-i) for i,v in enumerate(coef))/2)
    v=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
    hi=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
    X=(w+v.union(hi))*fac
    a=4096*r
    alias=B('2e-55')*a**429/(1-a**429)
    cutoff=(B(21000)/2450)**(k+33)*10**9*21000*(B('1.156')/(B('.0259')*B(21000).sqrt()))**2002
    assert 18*cutoff*10**13<B('1e-600') and 2*(k+1)*B('1.5e10')/B('.81')<10**13
    cost=fac*4096**k*(alias+cutoff*18*(k+1)*88008/B('.81'))
    tol=(X-cost)*r**k/fac
    print(n,'X',X.str(13),'fixed cost',cost.str(10),'per node',tol.str(10))
    if n<255:
        j=[39,34,30,27][n-251]
        assert tol>err[j]
        print('PASS conditional with j =',j,'lower', (X-cost-fac*err[j]/r**k).str(10))
    else:assert tol<0
ctx.dps=120
aa=B('.95753')
c=B('.743161')
a0=B('.957504')
ac=a0+ B('.000025')
assert abs(a0.tanh()-c)<B('.000005')
t=B('.076')
w=B('1.07')
p=c+B('.00003')+t
v=2+c-t-B('.00003')
def hh(a,w):
    b=(a*w).sinh()/w
    H=a*(a*w).cosh()-b
    return b,H,a*a*w*w*b-H
b,H,K=hh(ac,w)
b0,H0,K0=hh(a0,1)
z0=c*c-3
ze=p*p-c*c+w*w-1
Z=abs(z0)+ze
D0=2*c*H0+a0*b0*z0
eD=2*(p*H-c*H0)+(ac*b-a0*b0)*abs(z0)+ac*b*ze
# For the derivative use cancellations around the center.
iv=2+c
d0=-2*H0+2*c*K0/iv+a0*H0*z0/iv+2*a0*b0*(-c+1/iv)
ed=2*(H-H0)+2*(p*K/v-c*K0/iv)+ac*H*Z/v-a0*H0*abs(z0)/iv+2*(ac*b*(p+w*w/v)-a0*b0*(c+1/iv))
L=ac+1/v+(abs(d0)+ed)/(abs(D0)-eD)
print('D,Dprime,L', (abs(D0)-eD).str(8),(abs(d0)+ed).str(8),L.str(8))
assert abs(D0)-eD>B('1.65') and abs(d0)+ed<B('2.02') and L<B('2.55')
assert B('2.55')*(B('2.55')*B('.021')).exp()/2<B('1.7')
assert B('.0205')*B('1.15')*65*B('2.2')/4400<B('.001')
assert 20968*(2-(B('.135').exp()-1)/B('.135'))>19400
assert 1/(B(19400).sqrt()*B('.00724'))<B('.994')
for d in (144,195,349,640,1176):
    e=B(25)
    for _ in range(12): e=B('1e-8')*e**2+B(10)**(18-d)
    assert e<2*B(10)**(18-d)
for er in (8,11,12):
    e=B('.021')
    for d in (32,54,91,144,144,144):
        e=B('1.7')*e**2+B(10)**(10+er-d)
    assert e<B('2e-93')
    print('seed upper at', er,e.str(8))

# Independent integrals in powers of s for the two nonasymptotic tests of 259.
from functools import cache
ctx.dps=155
x=B(1)/11
J=[(1+9*x).log()/9]
for i in range(1,601): J.append((x**i/i-J[-1])/9)
pi=B.pi()
den=B('4503063780.4878928094','1e-8')
base=2*perm(246,10)
S=factorial(10)/(base*den)
def phi(m):return B(perm(m,11))/base
def noise(m):return phi(m)*B('1e21')/(den*B('1.1')**m)
def corr(m):
    H=1+(2*B('241.7255','.0005')/den if m%2==0 else 0)
    for l in Path('diag114-34.txt').read_text().splitlines():
        if l.startswith('amplitudes '):
            _,i,u,v=l.split()
            i=int(i)
            if 1<=i<=10:
                H-=((-1)**i*B(u)+(-1)**m*B(v))*(2*pi*pi)**i*B(1,'1.001e-7')/(pi*den*perm(m,i))
    d=B('.202895118378028313')
    return phi(m)*(H-B('.0485')*(2*pi*pi/d)**(m+1)/(den*d*factorial(m)*(m+2)*B(m+2).sqrt()))
@cache
def data(m):
    scale=B(perm(m,11))/factorial(10)
    M=[scale*10**d*sum((-1)**j*comb(m-11-d,j)*x**(11+j+d)/(11+j+d) for j in range(m-10-d)) for d in range(5)]
    G=scale*10**4*sum((-1)**j*comb(m-15,j)*(J[14+j]-11*J[15+j]) for j in range(m-14))
    assert 0<G<M[4]<M[0]<1
    return M,G
def A(m,H):
    M,_=data(m)
    return S*(B(H)*10**32*M[4]+10**28*sum(B(c,'.001')*v for c,v in zip(['6.3264','8.1258','9.315','9.627'],M)))
first={}
second={}
for m in range(249,600):
    j=248-m%2
    i=m-2
    G=lambda m:data(m)[1]
    L=G(m)/G(j)
    z=(B('90.8171') if j==247 else B('45.1246'))
    assert L>0
    first[m]=(corr(m)+L*z+A(m,'7.74')-L*A(j,'7.74')-(noise(m)**2+(L*noise(j))**2).sqrt())/(S*(L*data(j)[0][4]-data(m)[0][4]))
    D=((G(i)-G(m))/G(j)).min((noise(i)-noise(m))/noise(j))
    assert D>0
    z=(B('90.826') if j==247 else B('135.494'))
    second[m]=407-A(i,'2.99')+A(m,'2.99')+D*(A(j,'2.99')-z)-B('.1')*((noise(m)**2+((1-D)*noise(i))**2 if i==j else noise(m)**2+noise(i)**2+(D*noise(j))**2)).sqrt()
for t,k in [(first,261),(second,249)]:
    assert t[k]>0 and all(j==k or t[j]>t[k] for j in t)
    print('PASS 259 decisive row and margin',k,t[k].str(12))
# Independent polynomial multiplication at 260, twice the grid density.
ctx.dps=330
P=[B(1),B(-1)]
for j in range(1,215):
    if j in (35,108,178):continue
    c=-2*(2*j*B.pi()/429).cos()
    P=[v+w+c*y for v,w,y in zip(P+[B(0)]*2,[B(0)]*2+P,[B(0)]+P+[B(0)])]
assert len(P)==424 and P[-1].is_exact() and P[-1]==-1
cost=sum(abs(c)*(2*k-423)**2/4 for k,c in enumerate(P))
ctx.dps=50
N=32768
pk=B(0)
cs=[2*(2*j*B.pi()/429).cos() for j in (35,108,178)]
for i in range(N+1):
    a=B.pi()*i/N
    x=2*a.cos()
    pk=pk.max(abs(2*(429*a/2).sin()/((x-cs[0])*(x-cs[1])*(x-cs[2]))))
upper=pk+cost*(B.pi()/N)**2/8
assert upper<B("71.546") and cost<1382714
R=B(2)**-12
T=R/r
d=B('.00015')/R
c=(B.pi()/8).cos()
x=r/B('.00015')
y=d/T
local=upper*(1+T**(-2))**6/(1-T**(-858))*(1+x*x)*(1+2*c*x+x*x)/((1-y*y)*(1-2*c*y-y*y))
C0=(2*B.pi()**2)**250/(factorial(247)*226*227*den)
shift=C0*B('3.938e-1120')/(81*r**250)
diam=C0*B('4e-55')*d**4/(R**250*T**424)
assert shift>B('40.15') and diam<B('8.353') and diam/T<B('.219') and local<B('80.177')
print('PASS 260 sup, local, shift, diameter, reflected',*[a.str(10) for a in (upper,local,shift,diam,diam/T)])
