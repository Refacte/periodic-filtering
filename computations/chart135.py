"""Independent rational tests for Sections 928-938 and the signed-root bound.
No trajectories, projected measurements or geometric interval recurrences.
Assume the grouped chart sums, Section 918 costs and the analytic estimates.
"""
from fractions import Fraction as Q
from math import factorial as fac
assert __debug__
J,M=2450,21000
A=Q('19.7392089')  # upper bound on 2*pi^2
b=4503063779       # lower normalization
r=Q(1,4096)
R0=Q(59,10**7)
def exp_pair(x):
    assert 0<=x<2
    t=sum(x**i/fac(i) for i in range(20))
    return t,t+x**20/fac(20)/(1-x/21)
def upper(x):return exp_pair(x)[1]
def W(k):return A**k/(b*fac(k-1))
def checklog(x):
    # -log(1-x) <= x/(1-x)
    assert 0<x<1
    return x/(1-x)
def chart(L,K,D,R,C,t,d,rho,g,alias):
    D,R,C,t,d,rho,alias=map(Q,[D,R,C,t,d,rho,alias])
    # Sufficient bound for the slow pencil using -log(1-D) <= D/(1-D).
    assert (L-1)*checklog(D)<2*Q('3.14159')
    assert 2*D-checklog(D)>R*R
    assert C/(1-r*J/(M*D))<t
    h=checklog(r*J/M)
    u=Q('.0012')
    v=(1+2*checklog(u))/(1-2*h)
    assert (d*d+h)*v*upper(h*v)<u
    assert (d*d+h)*2*upper(h*v)/((1-u)*(1-2*h))<Q('.0024')
    assert d*d<R*R*(1-u)
    assert Q('1.06')**2*upper(1+2*t)*(Q('3.8')+t)*Q('1.03')<26
    assert 2*(Q('2.8')*t+(1+t)*t)<26
    assert Q('1.155')**2<min(rho*rho*d*d*M,Q('.008')**2*(M-Q('2.02')))
    assert t*(Q('.008')/R)**642<Q('1e-200')/M
    beta=(L-1)//2-543-33
    assert beta*(M-g)>g*M and g*(1-rho)>260
    def wall(l,v):return Q(M,5)*(Q('1.155')**2/(M*v*v))**((l+1)//2)
    wallM=wall(L,d)
    assert wallM<wall(2001,Q('.03248'))
    switch=36*2*10**9*C/(1-Q('.977')*r/D)*(Q('.015554')/R)**2002
    assert switch<Q('1e-300')
    gain=3*10**10*switch
    assert gain<Q('1e-285') and 88008*switch/(1-gain)<alias
    print('chart',L,K,'PASS shifts, walls, reciprocal, clock and residual prices')
    return wallM
M1=chart(2351,361,'.00264','.03004','.21','.213','.03001','.27',500,'1e-556')
M2=chart(4401,543,'.00141','.02223','.152','.156','.02220','.36',1500,'1e-295')
M3=chart(2351,369,'.00264','.03078','.218','.221','.03076','.26',500,'1e-556')
M4=chart(4001,543,'.001548','.02464','.199','.204','.02462','.325',1300,'1e-350')
assert 90*checklog(Q('.027'))<2*Q('3.14159')
assert 916*checklog(Q('.00625'))<2*Q('3.14159')
assert Q('.185')/(1-Q('1.67')*r/Q('.006'))<Q('.199')
assert Q('.185')/(1-Q('1.22')*r/Q('.006'))<Q('.20')
assert 6*Q('.20')*(Q('.024')/Q('.0364'))**642<Q('1e-116')
assert Q('.03630')**2<Q('.0364')**2*Q('.995')
def term(w,K,delta,G,X,debit=None,p=None,P=None,Z=None):
    H=W(K)*4096**K
    D=9*Q(M,J)**(K+delta)*w
    T=H*2*88008*Q('1.001')*D/Q('.81')
    assert T<Q(G) and T*Q((K-1)*(K-2),226*227)<Q(X)
    assert K%2==1 and A*4096>543
    if debit is not None:
        m2=2*(K-271)/(1-Q(K-21,K+3)**2)
        assert T*T*m2<Q(debit)**2
        assert 9*(4+2*(M-J))==333936
        e=Q(1,10**p)
        post=H*((77000000+Q('4.008'))*e+88221*(333936*e+D))
        assert post<Q(P) and post**2*m2<Q(Z)**2
    print('terminal',K,delta,'PASS G <',G,'X <',X,'post <',P or 'unused')
    return T
t1=term(M1,361,5,'3.70e-7','9.32e-7','1.40e-5',1018,'1.501e-7','5.64e-6')
t2=term(M2,543,5,'7.58e-31','4.33e-30','6.03e-29',1448,'6.14e-31','4.89e-29')
term(M2,543,28,'2.19e-9','1.25e-8','1.74e-7',1427,'1.193e-9','9.49e-8')
t3=term(M3,369,5,'3.857e-6','1.016e-5')
t4=term(M4,543,5,'1.004e-32','5.74e-32')
term(M4,543,28,'2.90e-11','1.66e-10')
# Signed gain at J.
d=Q('1.24')*r
e=Q('.052')*r+Q('.0015')/J
alpha=(Q('4.4')+Q('41.4')*Q('1.002'))*d*d/(2*(Q('.05')-d))
state=(Q('22.5')*Q('1.002')+Q('4.6'))*e+Q('1.4')*(Q('.013')*r+Q('.0001')/J)
extra=J*(Q('.48')*d+Q('1.1')*(alpha+state))/Q('.99')
assert Q('1.1')*(28*r+Q('.04')/J)<Q('.01')
assert extra>Q('1.75')*J*r+Q('.05')
assert Q('4.851')<extra+Q('2.4')*Q('1.187')**2<Q('4.852')
assert Q(M,J)**548<Q('2.057e511') and Q(M,J)**23>2*10**21
# Alternative constant-disk proof. s0,g0 are enclosures to within 1e-16.
a=Q('.957504')
s0=sum(a**i/fac(i) for i in range(1,20,2))
g0=sum(a**i/fac(i) for i in range(0,20,2))
assert exp_pair(a)[1]-exp_pair(a)[0]<Q('1e-16')
radius=Q('.001')
s_err=Q('1.55')*radius+Q('1e-16')
g_err=Q('1.18')*radius+Q('1e-16')
chi=s0/g0
c_err=(s_err+chi*g_err)/(g0-g_err)
assert 2+chi+c_err<Q('2.75') and 2-chi+c_err<Q('1.27')
as0=a*s0
as_err=s_err+radius*s0
dd0=a*g0-s0
dd_err=g_err+radius*g0+s_err
u0=as0+(chi-2)*dd0
v0=dd0+(chi-2)*as0
du=as_err+Q('1.27')*dd_err+c_err*abs(dd0)
dv=dd_err+Q('1.27')*as_err+c_err*abs(as0)
assert abs(u0)+du<Q('.67') and abs(v0)+dv<Q('1.03')
assert abs((chi+2)*v0+u0)-du-Q('2.75')*dv-c_err*abs(v0)>Q('2.09')
for z,sh,ch in [('1','1.18','1.55'),('1.08','1.306','1.65')]:
    lo,hi=exp_pair(Q(z))
    assert (hi-1/hi)/2<Q(sh) and (hi+1/lo)/2<Q(ch)
assert Q('1.306')<Q('1.21')*Q('1.08')
assert upper(Q('.08'))<Q('1.084')
assert Q('.084')*Q('.67')+Q('1.084')*Q('.08')*(Q('1.65')+Q('1.27')*Q('.55')+Q('.66'))<Q('.32')
assert Q('.084')*Q('1.03')+Q('1.084')*Q('.08')*(Q('1.31')+Q('1.27')*Q('.66')+Q('1.21')+Q('.66'))<Q('.44')
assert Q('.08')*Q('1.70')+Q('2.83')*Q('.44')+Q('1.08')*Q('.32')<Q('1.73')
assert Q('3.82')<11*Q('.36') and Q(J+1,J)**543<Q('1.25')
assert 3*Q('1.25e-10')<Q('.0005')/M
print('PASS signed transfer, scalar disk, derivative, determinant, first-exit margins')
# Native sweep constants. Retain the slightly larger original mesh.
old=Q(6381510,10**12)
assert R0<old
t=(M+32)*old/(1-old)
B=1+t/2+t*t/(6*(1-t/4))
assert B<2 and 1/((M-32)*(2-B))<Q('.00724')**2
c=Q('3.38')
v=Q('1.359')
tiny=Q('2e-30')
slack=1-Q('1e-280')
assert (77000000+tiny)*c+(59120+tiny)*v*294000<23900000000*slack
assert (59120+tiny)*v*143<11500000*slack
assert Q('3.94')+tiny<4*slack
print('PASS sample clock and residual charges with the reciprocal')
# Fourth disk, paying for the second fixed point.
g=Q('.31')
h=g/(4096-g)
assert h*(M+32)<Q('3.14159')
assert max(h/Q('.988'),h/(1-1/exp_pair(M*h)[0]))<Q('.009752')**2
s4=36*2*10**9*88008*Q('.085')/(1-g*r/Q('.000885'))*(Q('.009752')/Q('.01554'))**4402
assert s4<Q('1e-876') and s4/(1-Q('1e-280'))<Q('1e-874')
assert Q('19.739')*4096>89*Q('1.67')*543
assert Q('19.739')/R0>89*543
assert A<270
def alias(K,N,p,wall,fin,physical,root=None,mid='2e-148',fourth=False):
    assert N>K and R0*4096<g
    caps=[('1.67','1.4e-45'),('1.22',mid),('.977','2e-240')]
    if fourth:caps.append(('.31','1e-874'))
    prices=[W(K)*4096**K*Q(C)/Q(f)**K/((Q(f)/(4096*R0))**N-1) for f,C in caps]
    mean=W(K)*p/R0**K
    held=W(270)*4096**62*R0**N/(1-R0**N)
    assert held<Q('1e-2000')
    if K==369:
        assert sum(prices)<Q('3.085e-5') and mean<Q('.006096')
    elif K==543 and not fourth:
        assert max(prices)<Q('2.706e-23') and mean<Q('2.044e-25')
    cost=sum(prices)+mean
    assert cost+held<Q(fin) and cost+held+wall<Q(physical)
    if root:
        # Each non-held fee increases by >=89 per scalar step, hence by >=89^2 per parity step.
        ratio=Q(1,89**2)
        # triangle inequality handles the held polynomial separately
        assert (cost+wall)**2*K/(24*(1-ratio**2))<(Q(root)-Q('1e-1997'))**2
        assert Q(137*543,24)*held**2<Q('1e-1997')**2
    print('alias',K,N,'PASS finite <',fin,'physical <',physical,'signed root <',root or 'unused')
p1=Q(23900000000+11500000+4,10**1600)
p2=Q(23900000000+11500000+4,10**2320)
alias(361,489,p1,t1,'2e-9','3.72e-7','1.44e-6')
alias(543,744,p2,t2,'1e-21','1.01e-21','1.30e-22')
alias(543,744,p2,Q('1.2e-29'),'1e-14','1.01e-14',fourth=True)
alias(369,489,Q('1e-1614'),t3,'.006127','.00614','.0241',mid='1e-155')
alias(543,744,p2,t4,'1e-21','1.01e-21','1.30e-22')
# Signed root test. Both rational remainders decrease from i=272.
assert Q(9,272)+Q(361,270)<16
assert Q(100,272-7)+Q(144,272-9)<2
for i in range(272,544):
    v=Q(i-21,i+3)
    assert Q(24,i-7)+v*v*Q(24,i-9)<1-v*v
# Upper log2 using the positive atanh(1/3) expansion.
L=2*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(16))
U=L+2*Q(1,33*3**33)*Q(9,8)
assert Q('.12016')**2<L/48<U/48<Q('.12017')**2
print('PASS signed root squared factor below .12017^2')
