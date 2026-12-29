"""Independent outward arithmetic for the common inverse / circular extraction threshold."""
from flint import arb as B, ctx
assert __debug__
ctx.prec=360
def hull(lo,hi): return B(lo).union(B(hi))
pi=B.pi()
e=B(1).exp()
A=2*pi*pi
a0=B('3.83001609630907496270600612200963130114672513757185797222749469328271247525263461955875322273639291183')
# Isolate the nonzero root by strict concavity and opposite signs.
lo=a0-B('1e-100')
hi=a0+B('1e-100')
assert 4*(lo/2).tanh()>lo and 4*(hi/2).tanh()<hi
a=lo.union(hi)
s=(a/2).sinh()
assert (a/2).sinh()**(-1)<2*a/(a*a+pi*pi)
assert 1+pi.log()>a/2
assert 2*pi<B('6.29')
print('PASS critical value, strict vertical jump and unit cutoff',a.str(17))
# W(p)/a = sum C_n p^(n+1)/(n+1)^2. Legendre polynomials
# P_n(lambda) are bounded by 1. C_n = P_n - C_(n-1).
P=[B(1)]
z=a*a/8-1
assert 0<z<1
C=[]
for n in range(200):
    if n: P.append(((2*n-1)*z*P[n-1]-(n-1)*P[n-2])/n)
    C.append(P[n]-(C[-1] if n else 0))
def Opt(c):
    p=1-(-c).exp()
    assert 0<p<1 and c>0
    # Use a short truncation on extractions with c<1.
    n=50 if c<1 else 200
    ans=B(0)
    for j in range(n-1,-1,-1):
        ans=p*(ans+C[j]/((j+1)**2))
    err=p**(n+1)/((n+1)*(1-p))
    return a*(ans+B(0,err))/(2*c)
def data(c):
    p=1-(-c).exp()
    w=a-2*(s*(1-p)/(1+p)).asinh()
    wp=a*(1-p)/((1+p)*(1-2*z*p+p*p).sqrt())
    g=w/(2*(c.exp()-1))
    gp=(wp-2*g*c.exp())/(2*(c.exp()-1))
    b=Opt(c)
    f=b-g
    fp=-f/c-gp
    return w,b,f,fp
def rate(c,d):return d*Opt(c)-(e*A*d/c).log()
def test(c):
    w,b,f,fp=data(c)
    d=1/f
    return rate(c,d)
cl=B('.3229607288058110')
cr=B('.3229607288058111')
assert test(cl)>0>test(cr)
c=cl.union(cr)
w,b,f,fp=data(c)
d=1/f
q=w/c
dl=B('3.994801980321')
dr=B('3.994801980323')
assert dl<d<dr
assert B('3.24893873308')<q<B('3.24893873310')
assert B('1.62657011315')<b<B('1.62657011316')
assert 0<w<B('1.06')
print('PASS candidate d, c, q, rate',d.str(14),c.str(16),q.str(14),b.str(14))
# Verify a strict derivative margin throughout [.30,.35].
for i in range(3000,3500):
    w,b,f,fp=data(hull(i,i+1)/10000)
    assert f>0 and fp>B('.5'),(i,fp)
print('PASS F positive with F-prime > .5 in 500 closed intervals')
# B(c) decreases. Bound the logarithm at the other endpoint.
assert dr*a/2 - (e*A*dl/B('.1')).log() < 0
def cap(x,y,k):
    assert k<=30
    v=dr*Opt(x)-(e*A*dl/y).log()
    if v<0:
        return 1
    mid=(x+y)/2
    return cap(x,mid,k+1)+cap(mid,y,k+1)
count=sum(cap(B(x),B(y),0) for x,y in [('.1','.30'),('.35','1'),('1','1.5'),('1.5','3'),('3','6.29')])
print('PASS exterior bounds from .1 to .30 and .35 to 6.29, intervals',count)
# Harmonic minimum at the negative axis. Q analytic on the radius-4 disk.
assert -(2-B(1).cosh()).log()-(2-B(1).sinh()).log()-2*(1-(2-a).exp()).log()-2*(1-(-a).exp()).log()<2
assert -(2-B(1).sinh()).log()<B('.2')
h1=1/(4*a.sinh())
h2=B(1)/144-a.cosh()/(24*a.sinh()**2)
h3=(1+a.cosh()**2)/(192*a.sinh()**3)
r=B('1.06')
x=r/4
angle=4*abs(h2)*r**2+9*abs(h3)*r**3+2*x**4*(4-3*x)/(1-x)**2
x=B('.35')/2
clock=B('.2')*(x*(1+x)/(1-x)**3-x)
assert h1>0 and angle<B('.085') and clock<B('.039')
assert angle+clock<B('.15')
print('PASS angular higher harmonics of chart and clock',angle.str(10),clock.str(10))

