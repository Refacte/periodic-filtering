"""Independent partial checks of 223, analytical transfer of 229 and a proposed
larger radius for the finite map. Does not generate the tighter observations.
Run python -B reachcheck124.py with python-flint 0.9.0 in the edition directory.
"""
from flint import arb as B, arb_series as S, ctx
from pathlib import Path
from hashlib import sha256
from math import factorial
import json,gzip
from chain117 import unpack
if not __debug__:raise RuntimeError("assertions required")
def raw(name,digest):
    s=Path(name).read_bytes()
    if name.endswith('.gz'):s=gzip.decompress(s)
    assert sha256(s).hexdigest()==digest
    return s
data=raw('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8')
d,rows=json.loads(data)
def dyadic(power):
    pars,_=unpack(data)
    ctx.prec=340
    ctx.cap=230
    a=S([v*(B(2)**(16-power))**i for i,v in enumerate(pars[0].coeffs())])
    c=1-2/(1+(2*a).exp())
    return (B(1),B(1),c[0].mid(),(c[0]-2*a[0]).mid())
P=dyadic(11)
assert P==dyadic(12)
ctx.dps=125
one=B(1)
r=one/4096
J,M=2450,21000
# Independent first-derivative construction from the first spatial slots.
a=B(d[0][0]); c=a.tanh(); delay=(-4*a).exp()
assert B('.9575')<a<B('.95751')
da,dt=(B(row[1][0]) for row in rows)
def product(X,Y):
    return [X[i]*Y[j]+X[i+1]*Y[j+2] for i in [0,2] for j in [0,1]]
def inv(X):
    a,b,c,d=X
    return [x/(a*d-b*c) for x in (d,-b,-c,a)]
def norm(U):return max((abs(U[0])+abs(U[1])).upper(),(abs(U[2])+abs(U[3])).upper())
def block(sign):
    s=a.sinh();g=a.cosh()
    u=c+sign*2
    z=a*g-s
    fw=a*s+u*z
    ft=a*(g+u*s)-s
    ww=a*a*g+u*(a*a*s-2*z)
    wt=a*fw-z
    tt=a*a*(g+u*s)-2*a*s
    b=(one if sign<0 else -delay)/(a*a)
    return ([2-sign*c,B(sign),b*fw,b*ft],
            [sign*dt,sign*da,b*(ww*da+wt*dt),b*(wt*da+tt*dt)])
C,C1=block(-1)
_,D1=block(1)
P0=[1/c,one,one,c+2*(delay-1)/(1+delay)]
I=inv(product(C,P0))
def mixed(b,j):
    return product(I,product([-y-b*x for x,y in zip(C1,D1)],P0))[j]/(1+b)
P1=product(P0,[mixed(one,0),mixed(delay,1),B(0),B(0)])
assert norm(inv(P))<3 and norm(P)<3
assert norm([x-y for x,y in zip(P,(one,one,c,c-2*a))])<B('1e-98')
lim=norm(product(inv(P),P0))+B('.024')*norm(product(inv(P),P1))
assert lim<B('1.4')
print('PASS same dyadic frames, conversion',lim.str(10))
# Evaluate the impulse transfer backwards with ceiling division, no log/product rounding.
Q=10**60
def up(j,x):
    n=264*131072*J+175*(j-32)*J+5*(j-32)*131072
    v=100*(j-32)*131072*J
    return x+(x*n+v-1)//v
m=Q
s=0
for j in reversed(range(J,M)):
    s=Q+up(j,s)
    m=up(j,m)
assert s<2800000*Q and m<560*Q
assert B('1.1')/(1-B('1.1')*(28*one/131072+B('.04')/J))<B('1.11')
assert 1/B('.95')**2<B('1.11')
box=lim*(4*m*B('1e-1150')+B('1.11')**2*s*B('1e-1130'))/Q
f=B('1e-1120');o=3000*B('1e-1130')
cost=88000*box+77000000*o+B('4.008')*f+8*max(box,f,o)
assert cost<B('7.626e-1119')
# Also verify the printed .1-order safety allowances before conversion rounding.
x0=B('1.4')*(4*560*B('1e-1150')+B('1.11')**2*2800000*B('1e-1130'))
assert 88000*x0+77000000*o+B('4.008')*f+8*max(x0,f,o)<B('8e-1119')
print('PASS reverse integer bound',(m+Q//10**7-1)//(Q//10**7),(s+Q//10**7-1)//(Q//10**7),'units 1e-7, error',cost.str(9))
# Recheck the derivative table at the extra rate radius.
src=raw('local118.py','95d4819dbc578edd30e7539e262b0c47a3e32603bc798adf4a02a932500c17c8').decode()
src=src[:src.index("def check():")]
assert src.count("'.00031'")==1
ns={}
exec(src.replace("'.00031'","'.00034'"),ns)
for (l,h),(v,w) in zip(ns['test']((a,P0,P1),'.024','.054'),
        [('20.9','1.9'),('12.2','0'),('10.3','0'),('0','2.2'),('0','2.4'),('0','1.4')],strict=True):
    assert l<=B(v) and h<=B(w)
print('PASS six partial derivatives at .00034')
def terms(row,x,b=0):
    y=x*65536
    assert len(row)==63
    return sum(abs(B(row[i]))*y**i for i in reversed(range(b,63)))
def tail(x):return 2*(100*x)**63/(1-100*x)
def time(x,l,rate):
    t=(l+32)*x/(1-x)
    assert t<2*B.pi()
    bound=3+rate*(B(l).log()-(1-32*one/J).log()+t/2-(t/2).sin().log()+(t/2).log())
    return t,bound
def initial(x):return (x/(1-(-x).exp()))
def shift(x,s,rad,gain):
    y=rad/J
    b=x/(1-x)
    D=(1-2*(1-y).log())/(1-2*b)
    V=D*(D*b).exp()
    deriv=2*(D*b).exp()/(1-y)/(1-2*b)
    assert (s**2+b)*V<y
    assert (s**2+b)*deriv<gain/J
    assert s/(1-y).sqrt()<B('.024')
    assert (V+4*s*s)/(1-x)/(1-gain/J)<B('1.02')
    assert 4*s*s*rad*J/(1-y)/(1-gain/J)<12
    assert B('.51')*s*B('1.02')<B('.013') and B('.51')*s*12/J<B('.0001')
def transfer(x,d):
    p=B('.02')*x+B('.001')/J
    q=B('.052')*x+B('.001')/J
    h=B('.013')*x+B('.0001')/J
    assert B('.054')>B('2.23')*B('.024')+q
    assert B('1.1')*(B('20.9')*d+B('22.5')*p)<B('.01')
    fee=B('1.75')*x+B('.05')/J
    L=(B('4.4')+B('41.4')*B('1.002'))*d*d/(2*(B('.05')-d))
    V=B('22.5')*B('1.002')*p+B('4.6')*q+B('1.4')*h
    assert (B('.48')*d+B('1.1')*(L+V))/B('.99')<fee
    return fee
fee=transfer(r,B('1.24')*r)
assert B('2.4')*B('1.187')**2+fee*J<5
w=one/131072
assert 1/(2-((M+32)*w/(1-w)).expm1()/((M+32)*w/(1-w)))<B('1.10')
transfer(w,B('1.24')*w)
def check(g,old):
    x=g*r
    end,Bt=time(x,M,2 if old else B('1.89'))
    j,_=time(x,J,2)
    F=B('.82' if old else '.583')
    sj=B('.0236' if old else '.02382')
    sm=B('.0176' if old else '.02152')
    top=B('.0237' if old else '.0239')
    assert Bt<B('31.70') and B.pi()<end and -end.sin()>F
    for p,q,v in [(j,J,sj),(end,M,sm)]:
        assert initial(p)<v*v*(q-32) and p/F<v*v*(q-32)
    assert 2*sj**2<B('.0012')
    d0=B('.00031' if old else '.00034')
    assert terms(d[0],x,1)+tail(x)<d0
    assert terms(d[2],x)+tail(x)<B('1.89')
    z=x/B('.007')
    ct=B('.207')*z**63/(1-z)
    for row in rows:
        assert sum(terms(v,x,1)*B('.024')**i for i,v in enumerate(row))+ct<B('.02')*x
    shift(x,top,B('2.02' if old else '2.1'),B('4.1' if old else '4.25'))
    assert (B('.038')**2+x/(1-x))*B('1.03')<B('.01')
    assert B('.038')/B('.99').sqrt()<B('.04')
    assert B('.207')/(1-z)<B('.22')
    assert B('.22')*B('.6')**270+B('.024')**61/B('.23')**61<B('1e-40')/J
    G=(1+B('2.4')*top*top+transfer(x,d0))**(M-J)
    assert G<B('1e16')
    assert B('.131')/(1-x/B('.003'))<B('.15')
    assert B('.149')/(1-x/B('.006'))<B('.175')
    terminal=B('.6')*(sm/B('.026'))**(642 if old else 952)
    if not old:terminal+=B('.7')*(sm/B('.032'))**642
    H=3*G*(terminal+2*(M-J)*200000*(B('.024')/B('.038'))**642)
    comp=3*(H+B('.22')*(sj/B('.04'))**270+ct)
    assert H<B('1e-82' if old else '1.2e-63')
    assert comp<B('1e-62' if old else '1.2e-61')
    rate=10**6*tail(x)/(B('.001')-tail(x))
    assert rate<B('1e-88' if old else '1e-86')
    print('PASS radius',g.str(5),'time',Bt.str(8),'G',G.str(8),'terminal',comp.str(7))
    v=(g/2)**230/(1-g/2)
    L=B('1.4e10')
    assert L*(B('1e-76')+v*10**12+B('1e-57')+B('1.6e-20'))<B('1e-9')
    assert B('.501')*L*(v+B('1e-9')/(1-B('1e-9')))<8
    ordtail=3000*(B('3.5e-48')*3000*(g/2)**230+1000*(g/4)**230/(1-g/4))
    if old:
        o=9*B('2e-68')*g**229+ordtail+rate
        term=B('4e-66')*g**229+10*v+comp
        fold=B('4e-66')*g**229+10**6*v+rate
        assert ordtail<B('1e-96')
    else:
        t=g.log()/B(2).log()
        def interpolate(x,y):return B(x)**(1-t)*B(y)**t
        o=interpolate('1.8e-67','1.2e-49')+ordtail+rate
        term=interpolate('4e-66','3.5e-48')+10*(g/3)**230/(1-g/3)+comp
        fold=B('4e-80')+10**6*(g/4)**230/(1-g/4)+rate
        assert o<B('5.7e-65') and term<B('1.3e-61') and fold<B('5e-80')
    mx=max(o,term,fold)
    assert mx*B('1.5e10')<B('1e-37')
    cap=77000000*o+88000*term+B('4.008')*fold+8*mx
    assert cap<B('2.5e-56' if old else '1.45e-56')
    print('PASS residual and cap',o.str(7),term.str(7),fold.str(7),cap.str(7))
check(B('1.033'),True)
check(B('1.102'),False)

# Verify the larger reference disks with the same 340-bit dyadics.
z,v=time(3*r,J,2)
assert v<32 and z<B.pi() and initial(z)/(J-32)<B('.034')**2
assert terms(d[2],3*r)+tail(3*r)<2
assert B('.207')/(1-3*r/B('.007'))<B('.24')
assert terms(d[0],4*r,1)<B('.002')
dr=(2*a).exp()*B('.004').expm1()
assert 2*dr/(1+(2*a).exp()-dr)**2<B('.002')
assert c-B('.002')>B('.72') and c+B('.002')<B('.8')
assert (-4*(a-B('.002'))).exp()<B('.03')
assert a-B('.002')>B('.95') and a+B('.002')<1
assert 100*2*(B('1.155')/(B('.02598')*B(M).sqrt()))**2002<10**9*(B('1.187')/(B('.038')*B(M).sqrt()))**642
buf=json.loads(raw('jets118.gz','c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'))
assert [row[0] for row in buf]==list(range(J,-1,-1))
ctx.prec=340
def held(v):
    assert len(v)==63
    u=0
    for entry in reversed(v):u=u*256+abs(B(entry).mid())
    return u
assert all(held(x)<B('1.01') for row in buf[:-1] for x in row[1:3])
assert held(buf[-1][1])<2 and held(buf[-1][2])<B('1.01')
assert (B('2.8')*B('2.01')+B('2.01')*B('1.01'))/B('1.71')<B('5.2')
assert B('9.1')*6*B('6.3').exp()<10**6
assert 6*6*B('3.2').exp()<3000 and 2*6*B('3.2').exp()<1000
print('PASS time and chart at 3r, held chart inputs and raw equations at 4r')
# For the physical part the radii remain r*J/j. First compare on j>=M.
delta=B('.0012')
u=(1+delta)*J/4095/4
c=(u/u.tan()).sqrt()
assert 3+2*(B(M).log()-(1-delta).log()+2*u-((2*u).sin()/(2*u)).log())<delta*M
assert 2*one/M<delta
s=B('1.155')
assert (2-c+u/c)/(1-delta).sqrt()<s
assert 2*s**2/M<B('.001')
b=B('.02598');mu=B('.001');x=r*J/M
hh=x/(1-x)
D=(1-2*(1-mu).log())/(1-2*hh)
assert (b*b+hh)*D*(D*hh).exp()<mu
assert (b*b+hh)*2*(D*hh).exp()/(1-mu)/(1-2*hh)<B('.002')
assert b/(1-mu).sqrt()<B('.026')
assert B('.131')/(1-x/B('.003'))<B('.14')
assert s/(b*B(M).sqrt())<B('.31')
# Unscaled residual bounds on the remote chart.
e=B('1.44').exp()
assert e<5
assert (2+B('.8')+B('.22'))*B('.22')*2+B('1.22')*B('.22')*2<100
assert (1+B('.03'))*(1+2+B('.8')+B('.22'))*e/B('.95')**2<100
assert 2*100/(1-B('.31'))<600*2
assert 1000-263-33==704 and 704*(M-600)>600*M
assert 320-263-33==24 and 24*(J-10)>10*J
assert 2*264*B('1.5e10')/B('.81')<B('1e13')
print('PASS remote radius .02598 and positive-part comparison, weighted charge 2j')
# Coefficient price and lower witnesses. No claim on the availability of observations.
A=B('6381510e-12')/r
def multiplier(k):return (2*B.pi()**2/r)**k/(factorial(k-3)*227*226*B('4503063780.4878928094','1e-8'))
def charges(k,g,cap,p,cut,spatial,disk):
    eta=(B(M)/J)**(k+5)*B(cut)*M*(B(spatial)**2/(B(disk)**2*M))**1001
    assert 9*eta<B('1e-56') and 18*eta*10**13<B('1e-600')
    val=multiplier(k)
    h=val*9*2*(k+1)*88008*eta/B('.81')
    # Sum of the positive geometric alias sequence.
    w=val*B(cap)/g**k / ((g/A)**429-1)
    z=val*B('1.02')*B(10)**(-p)*4/(A**k*B.pi())
    return h,w,z
for k in range(228,256):
    h,y,z=charges(k,B('1.033'),'1e-55',1148,'1e9','1.156','.0259')
    assert h+y+z<B('.00018')
print('PASS 223 last charges',h.str(7),y.str(7),z.str(7))
g=B('1.102')
for k in range(228,264):
    h,y,z=charges(k,g,'2e-56',1180,2,'1.155','.02598')
    assert h+y+z<B('.00029')
    assert h+y+z/10<B('.00016')
print('PASS proposed order 264, last charges',h.str(7),y.str(7),z.str(7))
q=B('.6144')/g
b=A/g
assert 6*((q+b)/(1-q*b))**4<1
assert 6*B('1.02e-1179')/b**263<B('5.5e-57')
e=multiplier(263)*6*B('1.02e-1179')*q**4/A**263
f=multiplier(264)*B('5.5e-57')*q**4*b**429/g**264
assert e>B('.000633') and f>B('.000595')
print('PASS disk-class obstructions',e.str(7),f.str(7))
