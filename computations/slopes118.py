"""Row audit and log-weighted first-slope test. Run in the edition root.
Takes the certified amplitude intervals from multi115.log and endpoint111.log.
No import from the margin or recovery routines. No physical readings supplied.
"""
from math import prod, factorial
from pathlib import Path
import re
from flint import arb as R, ctx
if not __debug__: raise ValueError("Assertions must be enabled")
ctx.prec=350
N=2048
D=226*227
q=R(41)/1000
r=q.root(N)
E=R(1).exp()
A=2*R.pi()**2
radius=R('.202895118378028313')
def balls(line):
    return [R(s) for s in re.findall(r'\[[^]]+\]',line)]
K,L=balls(next(t for t in Path("endpoint111.log").read_text().splitlines()
              if t.startswith('PASS physical log constants K, L')))
b=L-K
assert 241<K<242 and 4503063780<b<4503063781
inp=[s for s in Path("multi115.log").read_text().splitlines() if s.startswith("J ")]
assert [int(l.split()[1]) for l in inp]==list(range(11))
co=[]
for i in (0,1):
    c=[]
    for j in range(1,11):
        u,v=balls(inp[j])
        c.append(A**j*((-1)**(j+1)*u+(-1)**(1+i)*v)/(R.pi()*b))
    assert all(z>0 for z in c) and 577<c[0]<578
    co.append(c)
def J(a):
    # Backward nested evaluation of the ten-term correction.
    z=R(0)
    for m,c in enumerate(reversed(co[a%2]),a-7):
        z=(c+z)/m
    return z
def U(a):return 1+2*(1-a%2)*K/b+J(a)
def s(a):return R((a+1)*(a+2))/D
def geom(a):
    k=a+3
    return R('.0485')*A**k/(b*radius**(k+1)*factorial(k-1)*(k+1)*R(k+1).sqrt())
assert A/radius<98 and s(N)*geom(N)<R("1e-40")
assert R(98)/(N+1)<R(1)/20
assert geom(500)<R('1e-100')
# For all a>=500 the omitted positive geometric term before s(a) is tiny.
def m(a):
    u=U(a)
    if a>=500:return s(a)*(u+R(0,'1e-100'))
    return s(a)*abs(u-geom(a))
margin={a:m(a) for a in range(225,N)}
assert U(225)<geom(225) and all(U(a)-geom(a)>1 for a in range(226,500))
assert all(0<J(a)<1 for a in (N,N+1))
assert all(U(a)>1 for a in (N,N+1))
assert all(R(N)/(N-7)*sum((i+1)*c/prod(range(N+2-i,N+3)) for i,c in enumerate(row))<R('.5') for row in co)
assert N*U(N)<(N+1)*U(N+1)
def f(j,l):return q**l*s(j+l*N)
def sign(j):return 1 if j==225 else -1
def G(j):
    # Enclosure of the known geometric aliases from the global geometric bound.
    return R(0,'1e-35')
# 161. Independent check with ball sums and the less sharp derivative estimate.
B=224381
assert B<N*m(N)<B+1
assert all(a*m(a)>N*m(N) for a in range(N+1,2301))
assert 2301**3>D*(B+1)
assert all(a*margin[a]<B for a in margin)
assert all(margin[a]>margin[225] for a in range(226,N))
for full,qlo,qhi,lb,ub,other in [
    (True,'.040155811','.040155813','4.39824697','4.39824714','4.3996178'),
    (False,'.040671218','.040671220','4.36845400','4.36845418','4.3715649')]:
    l,h=R(qlo),R(qhi)
    def debit(j,z):
        v=sum((z**i/(j+i*N))**2 for i in range(1,14))
        rem=z**28/((1-z*z)*(j+14*N)**2)
        return ((v+R(0,rem.upper()))*(B*B-((j*margin[j])**2 if full else 0))).sqrt()
    def val(j,z):return z.root(N)**j*(margin[j]-debit(j,z))
    assert 225*margin[225]<(N+225)*debit(225,l)
    assert (N-1)*margin[N-1]>(N-1+N/(1-h*h)**2)*debit(N-1,h)
    assert val(225,l)>val(N-1,l)>0 and 0<val(225,h)<val(N-1,h)
    assert val(225,h)>R(lb) and val(N-1,h)<R(ub)
    assert all(l.root(N)**j*(margin[j]-debit(j,h))>R(other) for j in range(226,N-1))
    print("PASS 161", "total" if full else "tail",qlo,qhi,lb,ub)
# 162, 163. All alias terms through 16 and a ratio-majorized remainder.
M=16
def tail(j):return f(j,M+1)/(1-R('.05'))
assert q*(1+R(1)/(M+1))**3<R('.05')
def Ap(j,p):
    v=sum(f(j,i)*(R(N)/(j+i*N))**p for i in range(1,M+1))
    return v+R(0,tail(j).upper())
def allowance(j,p,t):
    return r**j*(margin[j]+sign(j)*G(j)-t*Ap(j,p))
assert R('1.3381221')<U(N)<R('1.3381223')
assert allowance(225,R('3.15495'),U(N))<R('4.34')<allowance(225,R('3.15499'),U(N))
assert all(allowance(j,3,U(N))>R('4.34') for j in range(226,N))
assert all(allowance(j,0,1)>R('3.81') for j in range(225,N))
print("PASS 162, all retained rows, both power endpoints, constant envelope, parity test")
for rho,outer in [('1.0005',500000),('1.001',1000000),('1.006',2*10**11)]:
    rho=R(rho)
    def d(a):return R(1000)/(a+2)+(a+3)*outer/(b*rho**(a+3))
    assert rho>1+R(1)/(N+3) and d(N)<1
    for j in range(225,N):
        pay=sum(f(j,i)*(d(j+i*N)+sign(j)*J(j+i*N)) for i in range(1,M+1))
        assert r**j*(margin[j]-pay-2*tail(j)+sign(j)*G(j))>R('4.34')
print("PASS 163, signed sums with three original collars")
# 168. Combined jump and outer budget for a much smaller collar.
dl=R('0.0000484')
dh=R('0.0000485')
dsmall=R('0.000042')
assert 1000*dsmall+500000/(b*(1+dsmall).log())<E
assert 1+8*q/(1-R(27)/8*q)<R("1.381")
assert R("1.381")*(1+dh)/2<(1+dh)**(-(2*N+2))
assert (N-1+M*N+3)*(1+dh).log()<2
# Check strict monotonicity by a lower bound on the first derivative term
# divided by 2 log(rho) and an upper bound on the entire negative part.
assert q*(1+R(1)/9)**3<R('.06')
tmax=(1+dh).log()
assert (N-1+8*N+3)*tmax<1
xmax=(2*N+2)*tmax
good=(f(225,1)*(225+N+3))**2*(1-xmax)*(-2*xmax).exp()
bad=(f(N-1,9)*(N-1+9*N+3)/(1-R(".06")))**2
assert good>bad
def cap(j,delta):
    t=(1+delta).log()
    y=R(0)
    c=R(0)
    for i in range(1,M+1):
        a=j+i*N
        x=(a+3)*t
        w=f(j,i)
        y+=(w*x*(-x).exp())**2
        c+=w*J(a)
    # The unknown piece of Y has size <=sum f/e by the triangle inequality.
    # The unknown piece of C has size <=sum f since 0<J<1.
    return r**j*(margin[j]+sign(j)*(G(j)-c)-E*y.sqrt()+R(0,(2*tail(j)).upper()))
x=cap(N-1,dl)
y=cap(N-1,dh)
assert x>R('4.34')>y
z=min(cap(a,dh).lower() for a in range(225,N-1))
assert z>R("4.34")
print('PASS 168, cap for 2047 at endpoints',x.str(10),y.str(10))
print('PASS 168, all other rows at upper endpoint exceed',z.str(10))
print("PASS slope and L2 example at radius 1.000042")
print("Conditional tests only. No physical samples or finite-slit bounds supplied.")
