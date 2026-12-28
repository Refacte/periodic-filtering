"""Independent check of 231--235, Rise124 and the one-sided disk estimates.
Run with python-flint 0.9.0. Arithmetic checks only, no assumption on actual jumps.
"""
from pathlib import Path
from math import comb, factorial, perm
from functools import cache
from flint import arb as B, ctx
import re
if not __debug__:
    raise RuntimeError("enable assertions")
ctx.dps=135
F=2*perm(246,10)
A=2*B.pi()**2
Rg=B('0.202895118378028313')
line=next(l for l in Path("endpoint111.log").read_text().splitlines() if "physical log constants K, L" in l)
K,L=[B(l) for l in re.findall(r"\[[^\]]+\]",line)]
b=L-K
assert b>4503063779
coeff=[]
for i,ln in enumerate(l for l in Path("diag114-34.txt").read_text().splitlines() if l.startswith("amplitudes ")):
    _,s,l,r=ln.split()
    assert int(s)==i
    if 0<i<=10:
        coeff.append([(-(-1)**i*B(l)-(-1)**z*B(r))*A**i*(1+B(0,'1e-7'))/(B.pi()*b) for z in (0,1)])
assert len(coeff)==10 and all(x>0 for row in coeff for x in row)
@cache
def phi(j):
    return B(perm(j,11))/F
def geo(j):
    return B('.0485')*(A/Rg)**(j+1)/(Rg*factorial(j)*b*(j+2)*B(j+2).sqrt())
@cache
def margin(j):
    # Multiply the entire falling factorial through before summation.
    return phi(j)*(1+(2*K/b if j%2==0 else 0)-geo(j))+sum(c[j%2]*perm(j-h,11-h) for h,c in enumerate(coeff,1))/F
def anchor(i,x):
    return phi(i)*x*perm(227,2)/perm(i,2)-margin(i)
X={}
for l in Path("allorders122.log").read_text().splitlines():
    match=re.fullmatch(r'(\d+) (\[[^\]]+\]) [+-]',l)
    if match and 229<=int(match[1])<=247:
        X[int(match[1])-2]=B(match[2])
Z={j:anchor(j,X[j]) for j in X}
assert len(Z)==19 and B('92.97320')<Z[243]<B('92.97373') and B('92.38360')<Z[244]<B('92.50765')
assert anchor(247,B('29.1055'))>90 and anchor(248,B('26.58'))>-153
assert geo(600)<B('.01') and A/Rg<100
assert margin(249)>3117 and margin(250)>3117 and margin(250)>margin(249)
N=1926
weights={245:B(0)}
for m in range(246,4097):
    weights[m]=(B(m)/246)**(B(421)/50)/phi(m)**2
ss=[]
tt=[]
for j in (243,244):
    M=j+2*N
    s=weights[M]*M/24
    t=s+weights[M]*M**2/528
    assert s+sum(weights[j+2*i] for i in range(1,N+1))<B('.001')
    ss.append(s.upper())
    tt.append(t.upper())
D=2*(2*94**2*max(ss)+(N*max(ss)+max(tt))*290**2)
assert D<B('8e-11') and D/B('.004')/579<B('4e-11')
assert sum(weights[244+2*i]*min(i,18)**2 for i in range(1,N+1))/18>B('.004')
tau=B('24.2469')
assert B('.001').sqrt()*tau/B('.004')<192
assert B(28)<margin(245)/phi(245)*perm(245,2)/perm(227,2)
assert (margin(245)+94+192)/phi(245)*perm(245,2)/perm(227,2)<33
assert X[245].contains(B(28)) and X[245].contains(B(33))
print("PASS 231 masses, finite test vector, old 247 interval and truncation loss",D.str(9))
def riccati(j,l):
    # Complete squares directly with a unit initial state.
    g=B(0)
    gains=[]
    for i in range(N,0,-1):
        a=weights[j+2*i]+g
        assert 0<a<l
        g=l*a/(l-a)
        gains.append(g/l)
    z=B(1)
    cost=B(0)
    obs=B(0)
    for i,h in enumerate(reversed(gains),1):
        dx=h*z
        z+=dx
        cost+=dx**2
        obs+=weights[j+2*i]*z**2
    assert obs.overlaps(g+l*cost)
    return g,cost,obs
def values(l,a):
    return [x*a[0]**2+y*a[1]**2 for x,y in zip(riccati(243,l),riccati(244,l))]
low=list(map(B,['92.97320','92.38360']))
high=list(map(B,['92.97373','92.50765']))
l=B('.00610924757')
assert values(l,high)[0]+l*B('289.870153')**2+D<tau**2
l=B('.0061088715168')
_,cost,obs=values(l,low)
assert cost<B('289.893857')**2 and obs>tau**2
l=B('.006109')
for j,f in [(243,50283149468902),(244,36388323501759)]:
    assert f<riccati(j,l)[0]*10**16<f+1
S,E,_=values(l,[x.union(y) for x,y in zip(low,high)])
r=((tau**2-S)/l).sqrt()
assert B('289.870')<r<B('289.894') and B('289.842')<E.sqrt()<B('289.970')
assert S<76 and 76*(B('.101')/289)**2<2*l*289*B('3e-6')
# Price124 retained enclosures. Intersect with the older 243 bound.
a=[B('92.4191295144').union(B('92.4197702653'))]
assert B('92.38360')<a[0]<B('92.50765')
S,_,_=values(l,[Z[243],*a])
r=((tau**2-S)/l).sqrt()
assert r-B('4e-11')>B('289.886848') and r+B('3e-6')<B('289.887113')
print('PASS 232 forward equality reconstruction, original and refined bounds', (r-B('4e-11')).lower().str(12),(r+B('3e-6')).upper().str(12))
# Conditional beta integrals after x=1/(1+u). Powers are integrated directly.
rho=B('1.1')
S0=B(3628800)/(F*4503063779)
def integ(j,d,R):
    h=d+10
    return sum((-1)**k*comb(h,k)*(1-R**(-(j-h+k)))/(j-h+k) for k in range(h+1))*perm(j,11)/B(3628800)
@cache
def p(j):
    return integ(j,0,rho)
@cache
def mu(j):
    return integ(j,1,rho)/p(j)
@cache
def eta(j):
    return 10**21*phi(j)/4503063779/rho**j
@cache
def gap(m,i):
    h=(phi(m)*p(i)/(phi(i)*p(m)))**(B(1)/(m-i))
    assert 1<h<rho
    t=integ(m,0,h)/p(m)-integ(i,0,h)/p(i)
    assert 0<t<1
    return t
def extreme(vals,largest):
    f=max if largest else min
    j,v=f(vals.items(),key=lambda z:float(z[1]))
    for i,x in vals.items():
        if i!=j:assert (v>x if largest else v<x)
    return j,v
assert all(0<p(j)<p(j+1)<1 and mu(j)>mu(j+1)>0 and eta(j)>eta(j+1) for j in range(227,601))
tail11=1-integ(600,1,rho)*589/11
assert tail11<B('1e-5') and 600*(1-p(598))<B('.0001') and eta(598)<B('.0001')
assert 11*10**32*S0*(B(22)/(587*589)+11*tail11/589/p(600))<100
assert 601*599*10<600*589*11
for E,L,cap in [('.10',5,386),('.05',11,391),('.14',1,401)]:
    val={}
    for m in range(245,600):
        i=m-2
        r=p(m)/p(i)
        val[m]=(r-1)*407*((m-245)//2)+B(E)*(eta(m)**2+(r*eta(i))**2).sqrt()+L*10**32*S0*p(m)*(mu(i)-mu(m))
    j,v=extreme(val,True)
    assert v<cap
    print('PASS 233',E,L,j,v.str(9))
def projection(m,L):
    row=[]
    w=(p(m)/eta(m))**2
    for i in range(227,245):
        if (m-i)%2:continue
        g=(Z[i]/p(i)+margin(m)/p(m)-S0*L*10**32*(mu(i)-mu(m))).lower()
        c=(p(i)/eta(i))**2
        row.append((g,c))
    assert len(row)==9
    # The balancing root is the maximum weighted mean over descending prefixes.
    row.sort(key=lambda z:float(z[0]),reverse=True)
    t=B(0)
    a=B(0)
    d=w
    for g,c in row:
        a+=g*c
        d+=c
        t=t.max(a/d)
    assert all(g<t or g>t for g,c in row)
    assert (w*t).overlaps(sum(c*(g-t) for g,c in row if g>t))
    a=[(c*(g-t)).mid() if g>t else B(0) for g,c in row]
    assert all(h>=0 for h in a) and sum(a)>0
    return sum(h*g for h,(g,c) in zip(a,row))/(sum(a)**2/w+sum(h*h/c for h,(g,c) in zip(a,row))).sqrt()
for E,L,i in [('1.417',0,245),('1.234',5,245),('1.118',10,245),('.808',15,265)]:
    j,v=extreme({m:projection(m,L) for m in range(245,600)},False)
    assert v>B(E) and j==i
    print('PASS 234-235',E,L,j,v.str(9))
assert p(243)>B('.99') and B('.99')*phi(600)-S0*15*10**32*mu(243)>B('1.41')*(2*eta(243)+eta(600))

assert 600*(1-p(598))<B('1e-4') and p(247)>B('.998') and eta(247)<1638
def full(m):
    return B(m)*(m-1)/(m-11)/(m-12)
assert (full(600)/full(602)-1).sqrt()/2<B('.006')
assert 1+S0*B('6.36e31')*B('.006')<407
assert B('.99')*phi(600)-154>B('1.4')*1700+S0*B('7.60e31')
assert B('.99')*phi(600)-153>1630*600
for E,V in [('0','6.36'),('.10','2.91'),('.15','1.18')]:
    val={}
    for m in range(249,600):
        i=m-2
        r=p(m)/p(i)
        val[m]=(r-1)*(153+407*((m-249)//2))+B(E)*(eta(m)**2+(r*eta(i))**2).sqrt()+B(V)*10**31*S0*p(m)*gap(m,i)
    i,v=extreme(val,True)
    assert v<B('406.95') and i==249
    print('PASS step excursion',E,V,i,v.str(9))
for E,V,k in [('0','7.60',280),('.50','6.73',277),('1','5.6977',271),('1.25','4.99',263),('1.40','1.78',250)]:
    val={}
    for m in range(249,600):
        i=248-m%2
        z=90 if m%2 else -153
        n=(m-i)//2
        assert margin(m)+z>453*n and margin(m)+z>1630*B(n).sqrt()
        price=(eta(m)**2/p(m)**2+eta(i)**2/p(i)**2).sqrt()
        val[m]=(z/p(i)+margin(m)/p(m)-B(E)*price)/(S0*10**31*gap(m,i))
    i,v=extreme(val,False)
    assert v>B(V) and i==k
    print('PASS direct excursion and late walk',E,i,v.str(10))
# One-sided coefficient test and analytic disk estimates.
assert eta(249)<1482 and eta(249)+S0*B('2.737e30')<3117
assert B(1482)+S0*B('2.737e30')>3117 # do not discard the fraction in this very close comparison
assert eta(249)<B('1481.515')
assert B('1481.515')+S0*B('2.737e30')<3117
def moment(d):
    return integ(249,d,rho)/p(249)*10**d
for d,B0 in [(0,'2.73e30'),(4,'3.66e31'),(10,'2.91e32'),(23,'1.53e33')]:
    assert B(B0)*moment(d)<B('2.737e30')
    print('PASS disk',d,'moment',moment(d).str(11),'allowance',B0)
assert 2*(moment(4)-moment(8)+moment(12))<B('.130012')
assert B('2.10e31')*B('.130012')<B('2.737e30')
print('PASS harmonic limit 2.10e31 at d=4')
for d,r0,E0 in [(0,'.1','5.89e20'),(4,'.1','1.76e21'),(4,'.09','1.14e21'),(23,'.1','2.09e21')]:
    r,E=B(r0),B(E0)
    price=1482*E/10**21+2*S0*E/(B.pi()*r**10)*(B('.1')/r)**d*moment(d)
    assert price<3117
    print('PASS two sheets',d,r0,E0,'total',price.str(10))

# e_j(t^d) and g comparison, t = 10 u on the conditional interval.
@cache
def mom(m,d):
    return integ(m,d,rho)*10**d/p(m)
def delta(i,m,j):
    return mom(i,j)-mom(m,j)
for i in (247,248):
    m=i+2
    h=(phi(m)*p(i)/(phi(i)*p(m)))**(B(1)/2)
    neg=10**4*(integ(m,4,h)/p(m)-integ(i,4,h)/p(i))
    gain=(delta(i,m,4)-delta(i,m,5)-neg)/2
    assert neg>0 and gain>0
    print('PASS ordered harmonic density',i,gain.str(9))
def poly(i,m):
    return sum(delta(i,m,j) for j in (1,2,3))*10**29
def hsign(m,d,h0):
    i=248-m%2; z=90 if m%2 else -153
    G=z/p(i)+margin(m)/p(m)-B(h0)*(eta(m)**2/p(m)**2+eta(i)**2/p(i)**2).sqrt()
    return (G/S0-poly(i,m))/delta(i,m,d)/10**32
def hstep(m,d,h0):
    i=m-2
    r=p(m)/p(i)
    G=407-(153+407*((m-249)//2))*(r-1)-B(h0)*(eta(m)**2+(r*eta(i))**2).sqrt()
    return (G/(p(m)*S0)-poly(i,m))/delta(i,m,d)/10**32
for method,values in [(hsign,[('0','4.09'),('.5','3.54'),('1','2.88'),('1.25','2.42'),('1.4','.80')]),(hstep,[('0','2.85'),('.1','1.30'),('.15','.52')])]:
    for h0,g0 in values:
        k,g=extreme({m:method(m,4,h0) for m in range(249,600)},False)
        assert g>B(g0)
        print('PASS',method.__name__,h0,k,g.str(10))
assert B('.99')*phi(600)-154>B('1.4')*1700+S0*(B('4.09e32')+B('3e29'))
assert mom(598,4)<B('.00205') and sum(mom(598,j) for j in (1,2,3))<B('.235')
assert S0*(B('.00205')*B('2.85e32')+B('.235e29'))+1<407
print('PASS ordered harmonic tails')
