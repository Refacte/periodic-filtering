"""Independent scalar checks for 238, 239, 242 and 245 plus two extensions.
Use pinned endpoint data, first eleven log terms and four jump readings.
Requires the analytic and physical hypotheses stated in ObservReview126.md.
"""
from flint import arb as B,ctx
from math import factorial,perm,comb
from pathlib import Path
from functools import cache
if not __debug__:raise RuntimeError
ctx.dps=170
F=2*perm(246,10);pi=B.pi();A=2*pi**2
x=B(1)/11;rho=B(11)/10
b=B('4503063780.4878928094','1e-8')
S0=B(3628800)/(F*b)
h=[]
for l in Path('diag114-34.txt').read_text().splitlines():
    if not l.startswith('amplitudes '):continue
    _,i,u,v=l.split()
    i=int(i)
    if 1<=i<=10:h.append([(-(-1)**i*B(u)-(-1)**p*B(v))*A**i/(pi*b)*B(1,'1.001e-7') for p in (0,1)])
assert len(h)==10
def phi(m):return B(perm(m,11))/F
def eta(m):return phi(m)/(rho**m*b)*10**21
@cache
def margin(m):
    z=1 if m%2 else 1+2*B('241.7255','.0005')/b
    corr=B('.0485')*(A/B('.202895118378028313'))**(m+1)/(b*B('.202895118378028313')*factorial(m)*(m+2)*B(m+2).sqrt())
    return phi(m)*(z-corr+sum(v[m%2]/perm(m,i) for i,v in enumerate(h,1)))
@cache
def M(m,d):
    # Unconditional truncated moment, using the binomial form of the beta CDF.
    return B(10)**d*(perm(10+d,d)/B(perm(m-11,d)))*(1-sum(comb(m,k)*x**k*(1-x)**(m-k) for k in range(11+d)))
@cache
def p(m):return M(m,0)
@cache
def T(m,d):return M(m,d)/p(m)
# J integrates s^14 (1-s)^(m-15)/(1+9s) from zero to x.
J=(1+9*x).log()/9
for j in range(1,15):J=(x**j/j-J)/9
G={}
for m in range(15,601):
    C=B(perm(m,11))/3628800
    I=M(m,4)/C/10**4
    G[m]=(20*J-11*I)*C*10**4/9
    J=(10*J-I)/9
    assert 0<G[m]<M(m,4)<p(m)
# Four interval readings from coeff125.log, rescaled in units of 1e28.
def poly(d):return B('1e28')*B(['6.3264','8.1258','9.315','9.627'][d],'.001') 
for i in range(4):
    t=[line.split(' p ')[1].split(' tail ')[0] for line in Path('coeff125.log').read_text().splitlines() if line.startswith('parity ') and ('order '+str(i+11)+' p ') in line]
    assert len(t)==2 and all(poly(i).contains(B(s)) for s in t)
z={247:B('90.8171'),248:B('45.1246')}
def disc(m,i):
    r=G[m]/G[i]
    c=[M(m,j)-r*M(i,j) for j in range(5)]
    assert c[4]<0
    P=sum(poly(j)*c[j] for j in range(4))
    return r,P,-c[4]
def price(m,E):
    i=248-m%2
    r,P,V=disc(m,i)
    return (margin(m)+r*z[i]+P*S0-E*(eta(m)**2+(r*eta(i))**2).sqrt())/(S0*V*10**32)

def oldchecks():
    # Upper transfer with a rational majorant for (exp(t)-1)/t
    ctx.dps=85
    r=B('6381510e-12')
    q=B('9.4e-6')
    x=y=B('4e-20')
    for j in range(20999,2449,-1):
        t=(j+32)*r/(1-r)
        R=1+t/2+t**2/6+t**3/(24*(1-t/5))
        D=1/((j-32)*(2-R))
        assert 0<t<B('.135') and D<B('.0205')**2
        x,y=x+B('1.526')*D*x+B('.722')*D*y+q*(x+y)+B('1.087'),B('.0035')*x+B('.023')*y+q*(x+y)+B('1.087')
    assert 0<x<294000 and 0<y<1100
    print('PASS alternative terminal majorant',x.str(12),y.str(12))
    # Backward adjoint majorant with ratio bounded by rounded fixed-point steps
    scale=10**36
    g=78000*scale;beta=scale*16//1000;S=0
    def up(n,d):return (n+d-1)//d
    for j in range(2450,21000):
        S+=g*(102*scale-56*beta)//(100*scale)
        den=scale+1474*scale//(1000*(j+32))-3*scale//10**9-up(3501*beta,10**6)
        num=up(722*scale,1000*(j-32))+3*scale//10**9+up(2301*beta,10**5)
        g=g*den//scale
        beta=up(num*scale,den)
        assert den>scale and 0<beta<scale//1000
    assert S>15626100000*scale
    print('PASS fixed point reverse response above',S//scale)
    for i,lim,en in [(247,'454.7515','1665.3768'),(248,'464.4254','1694.7995')]:
        u=B('90.8171' if i==247 else '39.2714')
        for m in range(i+2,600,2):
            n=(m-i)//2
            assert margin(m)+u>B(lim)*n and margin(m)+u>B(en)*B(n).sqrt()
    assert B('.99')*phi(600)/600>1695
    print('PASS revised anchors')
    assert margin(249)>3117 and margin(250)>3117
    assert eta(249)<B('1481.515')
    assert B('1481.515')+S0*B('2.737e30')<3117<B(1482)+S0*B('2.737e30')
    assert T(249,4)<B('.074596') and B('3.66e31')*T(249,4)<B('2.737e30')
    for j in (247,248):
        assert G[j]/p(j)-G[j+2]/p(j+2)>B('.00021')
    print('PASS single adverse moment and crossing starts')
    for m in range(249,600):
        j=248-m%2
        i=m-2
        def loss(k,Y):
            return S0*(10**29*sum(T(k,d)-T(m,d) for d in range(1,4))+B(Y)*(T(k,4)-T(m,4)))
        s=(90 if j==247 else -153)/p(j)+margin(m)/p(m)
        assert s>loss(j,'2.8855e32')+((eta(j)/p(j))**2+(eta(m)/p(m))**2).sqrt()
        r=p(m)/p(i)
        assert (153+407*((m-249)//2))*(r-1)+B('.1')*(eta(m)**2+(r*eta(i))**2).sqrt()+p(m)*loss(i,'1.3048e32')<407
    print('PASS published ordered remainder thresholds')
    ctx.dps=170

def witness():
    r=B('6381510e-12');R=B(2)**-12
    u=R/r
    def a(y):return (1+y**2)*(1+2*(pi/8).cos()*y+y**2)
    assert a(R/B('.00015'))<25
    rad=78*a(r/B('.00015'))/85
    assert rad<B('.994')
    exact={k for k in range(429) if k==0 or k%39!=0}
    assert len(exact)==419 and {0,53,107,214,429-53,429-107,429-214}<=exact
    cap=B('1e-1120')*u**669*(1+1/u)/(1-u**(-11))*25/85
    assert cap<B('2.1e-62') and 13*cap+B('1.81e-55')<B('2e-55')
    d=B('1e-1120')*B('3.938')*(A/r)**250/(85*b*226*227*factorial(247))
    assert d>B('38.26') and d*phi(249)*226*227/(249*248)>4297
    print('PASS ten unknown nodes, 419 small and four large fixed',rad.str(9),cap.str(9),d.str(9))

@cache
def a(k,B0):return S0*(B(B0)*10**32*M(k,4)+sum(M(k,d)*poly(d) for d in range(4)))
def step(m,E,B0):
    j=248-m%2;i=m-2
    L=(G[i]-G[m])/G[j];R=(eta(i)-eta(m))/eta(j)
    assert (L<R or L>R) and L>0 and R>0
    r=L if L<R else R
    outer=(eta(m)**2+eta(i)**2+(eta(j)*r)**2-2*int(j==i)*r*eta(i)**2).sqrt()
    Zhi={247:B('90.826'),248:B('135.494')}[j]
    return a(i,B0)-a(m,B0) - r*(a(j,B0)-Zhi)+E*outer
def strict(d):
    i=min(d,key=lambda k:float(d[k]))
    assert all(i==j or d[j]>d[i] for j in d)
    return i,d[i]
oldchecks()
witness()
def harmonic():
    for E,V in [('0','11.02'),('.5','9.58'),('1','7.74'),('1.2','6.68'),('1.3','5.72'),('1.4','2.30')]:
        d={m:price(m,B(E)) for m in range(249,600)}
        i,mn=strict(d)
        assert mn>B(V)
        print('PASS normalized direct',E,i,mn.str(8))
    for E,V in [('0','6.48'),('.1','2.99'),('.15','1.24')]:
        d={m:407-step(m,B(E),V) for m in range(249,600)}
        i,mn=strict(d)
        assert mn>0 and i==249
        print('PASS endpoint step',E,V,i,mn.str(8))
    assert G[247]>B('.018') and G[248]>B('.018')
    assert M(247,4)<B('.077') and M(248,4)<B('.077')
    assert eta(247)<1640 and eta(248)<1640 and eta(598)<B('1e-6')
    assert T(598,4)<B('.00205') and sum(T(598,d) for d in range(1,4))<B('.235')
    assert 600*(1-p(598))<B('1e-4') and 407*600*(1-p(598))/p(598)+B('3e-6')<1
    assert B('.99')*phi(600)>B('1.4')*(1640+1)+S0*(4*10**29+B('11.02e32')*B('.077'))
    assert S0*(B('1.235e29')+B('6.48e32')*B('.00205'))*(1-rho**(-2))+1<407
    print('PASS tail budgets')
harmonic()
