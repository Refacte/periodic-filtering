"""Theorems 178-180 and 189. A new fixed-radius bound at the 21000 cutoff.
Run from the edition root with assertions enabled and python-flint 0.9.0.
"""
from pathlib import Path
from hashlib import sha256
from flint import arb as B, ctx
if not __debug__: raise RuntimeError('Enable assertions')
def file(name,key):
    data=Path(name).read_bytes()
    assert sha256(data).hexdigest()==key
    return data.decode('utf-8-sig')
file('profiles99.py','e778b6a0b3e9ca8c374395339192449b110fe255f55f33afb7821c10d2d513ea')
src=file('infinity100.py','2f478a91eb94e164edcf7572a67b6fb41d372075e0925862b1fb97377669d621')
local=file('local118.py','95d4819dbc578edd30e7539e262b0c47a3e32603bc798adf4a02a932500c17c8')
file('endpoint111.log','fbc08ea37b4dea82ca5e6494e54e3d8812e14b1f7b7e5d3665b75dff872c14f4')
file('multi115.log','27381f2e7494a5e47ca35e389b7779db0d83ce4e4b63794943d5b25092869bd7')
file('slitscheck119.py','9c10e05bc5808372aff0c0ec6bf479f1c8b06e4fff359ff15941bb090e1cd0b5')
from slitscheck119 import margin
from prefix114 import mm
import local118 as loc
for value,direction in [('.000048421184',1),('.000048421186',-1)]:
    assert direction*(margin(2047,B(value))-B('4.34'))>B('1e-9')
J=2450
assert 5*B('1.02')**2+B('.011')+B('.044')*(1+B(6)/J)<6
assert 1+B(10)/(J-10)<1+B(58)/J
print('PASS slit endpoints, weighted comparison, zero-mesh gain')
for L,m,b,cap in [(951,2400000,'.0318','4.17e-742'),(2001,21000,'.0259','7.33e-744'),(4001,13100,'.0179','1.80e-745')]:
    far=B('1e9')*m*(B('1.187')/(B(b)*B(m).sqrt()))**(L+1)
    eta=far*(B(m)/J)**262
    assert eta<B(cap)
    assert eta*B('.501')*B('1.2e674')*B('2e8')<B('6e-60')
    if m==21000:cut=eta
print('PASS all three strict replacement bounds')
ns={}
exec(src[:src.index("print('PASS transformed")],ns)
ac,P0,P1,h,t,z,X,AP,BP,H0,H = (ns[k] for k in 'a P0 P1 h t z X0 AP BP H0 H'.split())
w=B('.024')
def norm(v,start=0,n=420):
    return sum(abs(v[k])*w**(k-start) for k in range(start,n))
phi=norm(H[0]-H0,2)+norm(H[1],2)
d=abs(H0[0])-w*norm(H0,1)
tail=B('1e16')*(4*w)**420/(1-4*w)
assert d-tail>0 and (phi+2*tail/w**2)/(d-tail)<B('2.4')
assert (norm(H[2])+norm(H[3])+2*tail)/(d-tail)<1
def diff(i):
    x=z if i==-2 else X
    W=1+h(x);T=t(x)
    a=ac
    c=a.tanh();cp=1-c*c
    v=c+i-T
    p=(a*(T+W)).exp();q=(a*(T-W)).exp()
    dp=p*(T+W);dq=q*(T-W)
    g=(p+q)/2;b=(p-q)/(2*W)
    dg=(dp+dq)/2;db=(dp-dq)/(2*W)
    dw=a*W*b+v*(a*g-b)/W
    dt=a*(g+v*b)-b
    u=W*(b+a*db)+(cp*(a*g-b)+v*(g+a*dg-db))/W
    f=g+v*b+a*(dg+cp*b+v*db)-db
    m=(1 if i<0 else -(-4*a).exp())/(a*a)
    n=(-2/a if i<0 else -2/a-4)
    A=[(2+c-T if i<0 else 2-c+T),(-W if i<0 else W),m*dw,m*dt]
    D=[cp if i<0 else -cp,0,m*(u+n*dw),m*(f+n*dt)]
    bx=[x*y+r for y,r in zip(P1,P0)]
    return mm(A,bx),mm(D,bx)
Q,dQ=diff(-2)
V,dV=diff(2)
assert all((a[i]-b[i]).contains(0) for a,b in zip(Q+V,AP+BP) for i in range(32))
U=[v/H0 for v in H]
dB=[a-b for a,b in zip(dV,mm(dQ,U))]
dT=mm([Q[3]/H0,-Q[1]/H0,-Q[2]/H0,Q[0]/H0],dB)
assert all(q.prec>=32 for q in dT)
tail=B('1e16')*(5*w)**32/(1-5*w)
dTbound=max((norm(dT[i],0,32)+norm(dT[i+1],0,32)+2*tail).upper() for i in (0,2))
assert dTbound<B('.48')
print('PASS critical transfer', (phi/d).str(7),'and rate derivative',dTbound.str(7))
# Rate derivative bounds on an enlarged disk at the fixed critical states.
ns=loc.__dict__.copy()
f=local[local.index('def test('):local.index('def check():')]
assert f.count("ac,'.00031'")==1
exec(f.replace("ac,'.00031'","ac,'.05'"),ns)
uq,uv=ns['test']((ac,P0,P1),'.024','.054')[0]
assert uq<B('41.4') and uv<B('4.4')
ctx.prec=224
J=2450
M=21000
r=B(2)**-12
a=r
u=(M+32)*a/(2*(1-a))
assert u<B.pi()
assert 3+2*(B(M).log()-(1-B(32)/J).log()+u-(u.sin()/u).log())<32
def s(j,a):
    u=(j+32)*a/(4*(1-a))
    x=(u/u.tan()).sqrt()
    return (2-x+u/x)/B(j-32).sqrt()
assert 2*w*w<B('.0012')
assert 1+B(32)/J<B('1.02')
# In the fixed radius comparison the size bounds use J only.
assert (w*w+r/(1-r))*B('1.003')<B('2.02')/J
assert (w*w+r/(1-r))*B('2.01')<B('4.1')/J
assert B('.023972')/(1-B('2.02')/J).sqrt()<w
d0=1-B('4.1')/J
assert (B('1.003')+4*w*w)/(1-r)/d0<B('1.02')
assert 4*w*w*B('2.02')*J/(1-B('2.02')/J)/d0<12
assert B('.51')*w*B('1.02')<B('.013') and B('.51')*w*12/J<B('.0001')
assert w*B('2.23')+B('.052')*r+B('.001')/J<B('.054')
assert B('.02')+B('2.23')*B('.013')<B('.052')
assert (w/B('.23'))**61+B('.207')/(1-r/B('.007'))*(w/B('.04'))**270<B('1e-40')/J
assert B('1.1')*(28*r+B('.04')/J)<B('.01')
assert 1+B('2.4')*w*w<B('1.002')
print('PASS time, shift, chart and enlarged rate disk bounds')
fold=B('.501')*B('1.2e674')*B('2e8')
assert B('2.4')*B('1.02')**2+B('.011')+B('.044')*(1+B(3)/J)<3
assert B('2.23')*w+B('.052')*r+B('.001')/J<B('.054')
assert 2*B('1e-11')*3+B('1e-40')/J<B('.0001')/J
def check(a,S,transport,samples):
    a=B(a)
    assert a<=r
    assert s(M,a)<B(S)<B('.026')
    # The transfer is evaluated at the averaged current and delayed matrices.
    d=B('1.24')*a
    rate=(B('41.4')*B('1.002')+B('4.4'))*d*d/(2*(B('.05')-d))
    state=B('22.5')*B('1.002')*(B('.02')*a+B('.001')/J)+B('4.6')*(B('.052')*a+B('.001')/J)+B('1.4')*(B('.013')*a+B('.0001')/J)
    assert (d*B('.48')+B('1.1')*(rate+state))/(1-B('.01'))<B('1.75')*a+B('.05')/J
    gain=B(1)
    for j in range(J,M):
        z=s(j,a)
        assert z<B('.023972')
        gain*=1+B('2.4')*z**2+B('1.75')*a+B('.05')/J
    P=gain*(r/a)**229
    assert P<B(transport)
    print('PASS fixed radius',a.str(7),'terminal argument',s(M,a).str(7),'gain',gain.str(7),'converted',P.str(7))
    for rho,N,eps in samples:
        v=B(rho)
        alias=B('.131')*(v/B('.003'))**N/(1-(v/B('.003'))**N)/(1-a/B('.003'))
        cost=sum((a/v)**i for i in range(230))
        add=4*(alias+cost*B(eps))
        W=B('1e9')*M*(B('1.187')/(B('.038')*B(M).sqrt()))**642
        assert a>=J*r/M and add<W/100
        total=(P*add+cut)*fold
        print('  rule',rho,N,eps,'readout',total.str(7))
        assert total<B('1e-59')
check(r,'.023972','4.68e10',[('.000375',864,'1e-753'),('.00015',640,'1e-802')])
check('.000210','.018892','7.85e23',[('.000375',864,'1e-766')])
check('.000180','.016027','9.68e37',[('.000375',864,'1e-780')])
check('.000115','.011817','2.24e80',[('.00015',640,'1e-823')])

# Analytic fixed-position trajectory and optional whole-descent sample certificate.
assert B('.131')/(1-r/B('.003'))<B('.15')
lead=B('.15')*(B('.023972')/B('.026'))**642
block=B('2e5')*(B('.024')/B('.038'))**642
bound=B('4.68e10')*(4*lead+2*(M-J)*block)
assert bound<B('1e-12')
assert B('1.1')*(B('20.9')*B('.00031')+B('22.5')*(B('.01')+B('.6')*(w/B('.27'))**2))<B('.4')
assert B('.207')/(1-r/B('.007'))<B('.22')
print('PASS full analytic descent, framed error from 641 chart',bound.str(7))
for rho,N,eps in [('.000075',1536,'1e-876'),('.0001',2048,'1e-848'),('.000115',2304,'1e-834'),('.00015',3584,'1e-808')]:
    v=B(rho)
    e=3*B('4.68e10')*(4+2*(M-J))*B(eps)
    K=sum((r/v)**i for i in range(230))
    u=(v/r)**N
    alias=230*B('.054')*u/(1-u)
    frame=4*(e*K+alias)
    total=fold*(cut+frame)
    assert e<B('1e-12') and total<B('1e-59')
    print('PASS trajectory samples',rho,N,eps,'readout',total.str(7))
