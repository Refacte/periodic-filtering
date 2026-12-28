"""Checks for BridgeReview118.md. Run from the edition root.
Independent scalar audit and reuse of the recorded 117 chain inequalities.
"""
from pathlib import Path
from hashlib import sha256
from math import factorial
import json,re
from flint import arb as B, arb_series as S, ctx
if not __debug__:raise RuntimeError('enable assertions')
def read(path,digest):
    b=Path(path).read_bytes()
    assert sha256(b).hexdigest()==digest
    return b.decode('ascii')
chart=read('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8')
trial=read('trial108/coeff108-1150.txt','8b6a072e150d57b6fc4abe7485ddfd1572e41c50e430650080dd0d1fcb5aa191')
ctx.cap=63;ctx.prec=1370
data,rows=json.loads(chart)
assert len(data)==6 and len(rows)==2 and all(len(r)==270 for r in rows)
assert all(len(x)==63 for x in [*data,*rows[0],*rows[1]])
a0=B(2)**-18
R=4*a0
a,he,sig,b,ell,y=[S(list(map(B,t))) for t in data]
nT=[(int(v.split()[0]),B(v.split()[1])) for v in trial.splitlines()]
assert [i for i,t in nT[:63]]==list(range(1,64))
T=S([0]+[t*(R**i) for i,t in nT[:62]])
E=S([0,R])
F=(ell/ell[0]).log()+b*he.log()-E*he*y/2
def zero(v):
    assert v.prec>=63
    return all(v[j].contains(0) for j in range(63))
for v in (F-T,1+sig*he*E-2*b,he-S([R**j/(j+1) for j in range(63)])):
    assert zero(v)
    assert sum(abs(v[j]) for j in range(63))<B('1e-350')
for row in rows:
    for z,k,c in (('.23',0,B(1)),('.04',1,B('.02')*a0)):
        assert sum(sum(abs(B(s))/4**i for i,s in enumerate(line) if i>=k)*B(z)**j
            for j,line in enumerate(row))<c
print('PASS chart, trial, gauge identities through 62 and independent scaled chart bounds')
# Old conversion changed by exactly the trial change at degree 49.
bad=T+S([0]*49+[B('1e99')*R**49])
assert not zero(F-bad)
z49=B('1.19866e30','9.59e24')+B('1e99')
assert z49>B('1e98')
print('PASS altered row 49 still positive, rejected by gauge identity')
ctx.prec=256
J=2450
x=B('.0094')*B('1.02')
assert (x+2/(B('.98')*J))/(1-x)<B('.012')
wh=B('1.06')
loss=1/(1-B('2.12')/J)
s2=B('1.02')**2
assert 4*s2*wh*J/(J-wh)*loss<B('4.6')
assert B('1.001')*(B('1.002')+4*s2/J)*loss<B('1.03')
assert B('.021')+B('.6')/B('.27')*B('.012')<B('.05')
assert B('.6')/B('.27')*B('.000021')+B('1e-12')+B('1e-51')<B('.00005')
assert B('2.4')*B('4.9')*4+B('1.13')*(B('4.9')*B('12.8')+8)<128
assert 2-B('1.359')>0
assert B('5.2').exp()*(1+B('4.9')+2)*4<B('1e4')
assert 6-(16+4*B('.62'))*B('.958')/3>0
assert B('1e-239')*3000+10*(B('1e20')*B('1e-318'))+B('1e-250')<B('4e-236')
# j=1 fails the time claim without the lower restriction.
assert 1+B('.02')+2*B('.022')<4
print('PASS corrected derivative estimates, finite Hessian and sign conversion')
for (M,r,U,D,C,l,H0) in [
 (131072,B(2)**-24,B('.010'),B('.002'),B('.050'),B('.009'),B('1e-90')),
 (39000,B(2)**-22,B('.014'),B('.005'),B('.068'),B('.013'),B('1e-76'))]:
    def H(i):
        return H0*(B(J)/i)**9*(-6500*r*(i-J)).exp()
    assert M*r<B('.00935') and l/(1-B('.001')).sqrt()<U
    assert (l*l+B('1.001')*r)*B('1.01')<B('.001')
    assert (l*l+B('1.001')*r)*B('2.1')<B('.001')
    assert C/(1-r/D)*(r/D)**63*(B('.23')/U)**139<B('1e-90')
    assert C/(1-r/D)*(r/D)**63*(B('.04')/U)**139<B('1e-160')
    assert C/(1-a0/D)*(a0/D)**63*(B('.021')/U)**139<B('1e-120')
    assert C/(1-r/D)*(B('1.1')/(U*B(M).sqrt()))**140<B('1e-51')/M
    s=B('1.02')/B(M).sqrt()
    assert s/l<B('.5')
    mismatch=(s/B('.23'))**140+C/(1-r/D)*((s/U)**270+(r/D)**63)
    W=10**9*M*(s/l)**642
    assert 3*12*s<B('.3')
    assert 10*(mismatch+3*W)<H(M)
    assert W<B('1e-240')
    for i in (J,M):
        assert B('1e6')*i*(B('5.1')/B(i).sqrt())**140 < H(i)/100
    print('PASS bridge',M,'mismatch',mismatch.str(7),'W',W.str(7),'H(M)',H(M).str(7))
# Padding budgets at the larger radius.
tau=(r/a0)**63
assert tau<B('1.39e-76')
assert 9*H0+3*(3*tau+B('1e-140')+9*B('1e-78'))<B('4e-74')
assert 1001*B('1e8')*tau<B('1e-64')
assert 3*3*B('1e-64')*B('1e5')+B('9e8')*tau<B('1e-57')
assert 2*B('1e-57')*1001+B('9e8')**2*tau<B('1e-16')
assert 6*tau*16<100*tau
q=B('4e13')
A=B('1e-67'); d=B('1e-39')
v=B('2e-43')
assert 1001*q*B('1e-60')+2*A<v
assert 2*d+3003*v+6*A<3*d
assert 3003*(B('1e5')*tau+B('1e-300')+d*(B('4e5')*tau+B('1e-295'))+B('2e4')*(3*d)**2)<A
assert 3003*B('1e4')*3*3*d<B('.5')
assert 2*(1001+1)*A<q*B('1e-77')
log=read('chain117.log','d987f3060709140aac82f4eacf1fa37e3ee0efbe93b99bec9b6bac1fae4d7bdd')
gauge=read('gauge117.log','4b31cbd8103af8c3252e2676317c5c886d1910f60298176cb00697f173802c85')
last=re.findall(r'^coarse (\[.*\])$',log,re.M)
assert len(last)==1 and B(last[0])<B('4.964e-63')
last_err=B('2.1e-46')
assert 1001*q*B('4.964e-63')+2*A<last_err
assert B('1e28')*tau<B('2e-48')
cost=3003*last_err+B('1e20')*(10*d)**2+B('2e-48')
assert 11*cost<B('1e-41')
print('PASS finite regular, paired and stationary perturbation tests')
for n,limit in [(229,'1e1317'),(230,'4e1322')]:
    weight=(2*B.pi()**2)**(n-1)/factorial(n-2)
    scale=B((n-2)*(n-3))/(227*226)
    assert (B('1.001')*B('1e-41')+2*r**(n-1-62))/2<B('1e-41')
    V,boundary=re.findall(r'^index '+str(n)+r' gauge (\[.*\]) boundary (\[.*\])',gauge,re.M)[0]
    assert abs(B(V)+B(boundary))<40
    answer=scale*weight*B('1e-41')/(4503063780*r**(n-1))+40
    assert answer<B(limit)
    print('PASS',n,'bound',answer.str(8))
