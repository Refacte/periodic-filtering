"""Scalar transfer, lift of the stationary Jacobian and sampling bounds.
Run with python -B transfercheck121.py from the edition root, after the
earlier site and chart replays. Assumes the analytic and interval premises.
"""
from pathlib import Path
from hashlib import sha256
from flint import arb as B,ctx
if not __debug__: raise RuntimeError('Enable assertions')
src=Path('infinity100.py').read_bytes()
assert sha256(src).hexdigest()=='2f478a91eb94e164edcf7572a67b6fb41d372075e0925862b1fb97377669d621'
ns={}
src=src.decode('utf8')
exec(src[:src.index("print('PASS transformed")],ns)
a,c,h,t,x,X,Q,V,mul,adj,det,P0,P1=(ns[k] for k in 'a chi h t z X0 AP BP mul adj det P0 P1'.split())
# Recompute the rate derivative by differentiating the residual first.
def dblock(i,C):
    y=x if i<0 else X
    T=t(y)
    w=1+h(y)
    b=((a*(T+w)).exp()-(a*(T-w)).exp())/(2*w)
    g=((a*(T+w)).exp()+(a*(T-w)).exp())/2
    v=c+i-T
    H=w*w+v*T+1-c*c
    dw=(c+i)*a*w*b+2*w*b+H*(a*g-b)/w
    dt=(c+i)*a*g+(v-T)*b+H*a*b
    m=(1 if i<0 else -(-4*a).exp())/a**2
    A=mul([1-c*c if i<0 else c*c-1,0,m*dw,m*dt],[u+y*v for u,v in zip(P0,P1)])
    for j in (2,3): A[j]+=(-2/a if i<0 else -2/a-4)*C[j]
    return A
invQ=[v/det(Q) for v in adj(Q)]
T=mul(invQ,V)
D=mul(invQ,[v-u for u,v in zip(mul(dblock(-2,Q),T),dblock(2,V))])
n=44
q=B('.024')
def row(M,i,k,C):
    assert all(v.prec>=n for v in M)
    return sum((abs(M[i][j])+abs(M[i+1][j]))*q**(j-k) for j in range(k,n))+2*C*(5*q)**n/(1-5*q)/q**k
# The first-row constant and linear cancellation follows from the exact frame.
assert all((T[i][k]-(1 if i==k==0 else 0)).contains(0) for i in (0,1) for k in (0,1))
quad=row(T,0,2,2)
dot=max(row(D,i,0,10**16).upper() for i in (0,2))
assert quad<B('2.254') and row(T,2,0,2)<1 and dot<B('.48')
print('PASS direct transfer and mixed derivative',quad.str(9),dot.str(9))
ctx.prec=224
J,M=2450,21000
r=B(2)**-12
R=2*r
G=B('4.68e10')
d=B('1.24')*r
# Guard the shift comparison, rate cancellation and every transfer factor.
w=B('2.02')/J
hh=r/(1-r)
D=(1-2*(1-w).log())/(1-2*hh)
assert (q*q+hh)*D*(hh*D).exp()<w
assert (q*q+hh)*2/(1-w)/(1-2*hh)*(hh*D).exp()<B('4.1')/J
assert B('.023972')/(1-w).sqrt()<q
assert B('1.1')*(B('20.9')*d+B('22.5')*(B('.02')*r+B('.001')/J))<B('.01')
la=(B('4.4')+B('41.4')*B('1.002'))*d*d/(2*(B('.05')-d))
ls=B('22.5')*B('1.002')*(B('.02')*r+B('.001')/J)+B('4.6')*(B('.052')*r+B('.001')/J)+B('1.4')*(B('.013')*r+B('.0001')/J)
surcharge=(B('.48')*d+B('1.1')*(la+ls))/B('.99')
fee=B('1.75')*r+B('.05')/J
assert surcharge<fee
gain=B(1)
for j in range(J,M+1):
    u=(j+32)*hh/4
    C=(u*u.cos()/u.sin()).sqrt()
    b=(2-C+u/C)/B(j-32).sqrt()
    assert b<B('.023972')
    if j<M:gain*=1+B('2.4')*b*b+fee
assert gain<G
print('PASS transfer charge and product',surcharge.str(9),gain.str(9))
# Scalar-only enclosure of E(z)^(-1), then the returned endpoint.
z=B('5.14')
assert (M+32)*hh<z<2*B.pi()
assert z/(1-B(-1).exp())<B('8.14')
assert B('.5').exp()*z/2/(z/2).sin()<B('8.14')
sM=B('.0198')
assert B('8.14')/(M-32)<sM*sM
lead=B('.15')*(sM/B('.026'))**642
returned=3*G*(4*lead+2*(M-J)*2*10**5*(q/B('.038'))**642)
assert returned<B('1e-65')
print('PASS physical scalar return versus chart 641',returned.str(9))
# Fold bounds at the exact dyadic proposals and auxiliary complex disks.
cap=B('1e-3')
H=B('1e9')
da=B('.00162')
assert B('.012443')*R/B('.01')+cap<da
dr=B('1.916').exp()*((2*da).exp()-1)
assert dr<B('.023')
assert 2*dr/(1+B('1.90').exp()-dr)**2<B('.001')
assert B('.95').tanh()>B('.73') and B('.958').tanh()<B('.75')
assert (-4*(B('.95')-da)).exp()<B('.03')
assert 2+B('.72')-B('1.1')>B('1.6')
assert (B('2.8')+B('2.8')*B('1.1')+B('2.1')*B('1.1'))/B('1.6')<B('5.2')
assert 3000*2*5*B('3.2').exp()<H
assert (B('3.9')+B('5.2'))*6*B('6.3').exp()<H
assert B('.207')/(1-r/B('.007'))<B('.22')
assert B('.207')*(r/B('.007'))**63/(1-r/B('.007'))<B('1e-92')
assert 2*(R/B('.01'))**63/(1-R/B('.01'))<B('6e-83')
err=B('1e-60')
assert H*B('6e-83')/(cap-B('6e-83'))<err
assert 3*(returned+B('.22')*B('.6')**270+B('1e-92'))<err
# Perturbing the exact terminal position by the time residual in R jets.
dt=B('2e-80')
assert 3*2*dt/(1-2*dt)<B('1e-76')
slope=3*(8*dt/(1-2*dt)**2+500*B('1e-89'))
assert slope<B('1e-76')
assert B('3.4e-48')+B('1e-76')<B('3.5e-48')
# Jet inverse on all right sides. The folded variable enters the states via p_i.
c0=270000+166000000
c1=8*(1+10*c0)
L=B('1.4e10')
assert c1<L and c0+B('.09')*c1<L
tail=B(2)**-229
tau=B('1e-36')
e0=B('3.5e-48')+tail*H+err
assert e0<B('4e-48')
# Defect of lifted right inverse at any point of the tau ball.
defect=L*(B('1e-76')+tail*H/cap+err/cap+4*H*tau/(cap/2)**2)
assert defect<B('1e-9') and tau<cap/4
assert L*e0/(1-defect)<B('1e-37') and L/(1-defect)<B('1.5e10')
print('PASS scalar fold residual and inverse defect',e0.str(9),defect.str(9))
print('PASS scalar displacement', (L*e0/(1-defect)).str(9))
# For a direct forecast apply the raw terminal and ordinary costs separately.
cost=3*G*(4+2*(M-J))
D=B('1e-9')
assert 3*cost>B(3000) and B('1.5e10')*3*cost<B('2.4e26')
assert L/(1-D)*4*H*tau/(cap/2)**2<B('1e-9')
assert L/(1-D)*e0/(1-D)<B('1e-37')
assert B('.501')*L*(tail+D/(1-D))<8
assert 77000000*3000+(88000+8)*3*cost+B('4.008')<B('1.4e21')
print('PASS signed scalar direct readout', (77000000*3000+(88000+8)*3*cost+B('4.008')).str(9))
cut=B('1e9')*M*(B('1.187')/(B('.0259')*B(M).sqrt()))**2002*(B(M)/J)**262
omitted=cut*B('.501')*B('1.2e674')*B('2e8')
assert omitted<B('1e-60')
for rho,n,k in [('.000075',1536,876),('.000100',2048,848),('.000115',2304,834),('.000150',3584,808)]:
    a=B(rho)/r
    assert a<1 and n>229
    alias=B('1e-37')*a**n/(1-a**n)
    node=B('1.4e21')*B(10)**(-k)
    out=omitted+B('1.2e674')*(B('.501')*alias+node/a**229)
    assert out<B('1e-59') and cost*B(10)**(-k)<B('1e-12')
    print('PASS direct fold sampling',rho,n,k,'readout',out.str(9))
