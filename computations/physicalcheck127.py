"""Theorem 251 and physical jump on the original collar. Uses stored chart/return
data and the analytic premises in PhysicalReview127.md, including 591, 641, 708-711.
No project arithmetic imported. Assertions are mandatory."""
from flint import arb as B, acb as C, ctx
from math import factorial,comb
from pathlib import Path
import json
if not __debug__: raise RuntimeError
ctx.prec=800
pi=B.pi()
d,f=json.loads(Path('chart125.json').read_text())
tracks=json.loads(Path('proj125.json').read_text())
assert len(tracks)==12 and all(len(v)==15 for v in tracks)
r=B(2)**-24; R=B('1e-13')
for row in f:
    assert len(row)==222 and all(len(v)==16 for v in row)
    for s,x in [('.23','1'),('.15','.6')]:
        assert sum(B(s)**i*sum(abs(B(z)) for z in v[:15]) for i,v in enumerate(row))<B(x)
    assert sum(B('.15')**i*sum(abs(B(z)) for z in v[1:15]) for i,v in enumerate(row))<B('1e-7')
    full=lambda i: sum(abs(B(z)) for z in row[i][:15])
    diff=lambda i:sum(abs(B(z)) for z in row[i][int(i<=60):15])
    for func,bd in [(full,'5'),(diff,'1e-6')]:
        assert sum(i*B('.15')**(i-1)*func(i) for i in range(1,222))<B(bd)
    assert sum(B('.15')**i*diff(i) for i in range(222))<B('1e-7')
assert B('1.88')<B(d[2][0])<2
low=0
for k in range(15):
    u=sum(C(B(x[k][0]),B(x[k][1]))*C(0,pi*j/6).exp() for j,x in enumerate(tracks))
    low+=(abs(u)*(68*pi).exp()/12/r**k+B('2e-11'))*R**k
assert low<1
print('PASS short chart and projected low norm',low.str(8))
J=2450; M=10**7*2**157
assert 10**54<M<2*10**54
# The original 251.
assert B('.207')*(B('.25')/B('.040'))**60*241*2/B('.007')<10**55
assert B('1e-135')*10**60<B('1.001e-75')
assert (8*10**50*10**12)**2*1004<10**130
assert B(10)**3120*B('1e130')**(-28)<B('1e-400')
assert B(10)**35*B('1e130')**B('2.5')*B('1e-12024')<B('1e-11020')
assert J-3-2*((B('2.1')*J).log()+pi)>B('.988')*J
assert B('1.02')/B(J).sqrt()<B('.021')
assert 5*B('1e-25')*(B('5.1')/B(J).sqrt())**61 * J*B(J).sqrt()*(1+B(J)/28)<B('1e-76')
assert (B('.021')/B('.23'))**61+B('.207')*(B('.021')/B('.04'))**222<B('1e-60')
assert B('1.5e10')*16*2*10**9*B('1e-36')/B('.001')**2<B('1e-8')
assert B('1.5e10')*(B('4e-48')+B('1e-58'))<B('8e-38')
print('PASS 251 end budgets and mixed Cauchy')
# Stronger short chart and real interface.
tail=B('.207')*(B('.155')/B('.04'))**221*(R/B('.007'))**15/(1-R/B('.007'))
assert tail<B('1e-33')
assert (B('.15')**2+2*r)*B('1.23')*B('1.01')<B('.03')
assert B('.15')/B('.97').sqrt()<B('.155')
assert 10**5*(R/r)**15/(1-R/r)+10**5*tail<B('1e-27')
def fr(s):
    return 2*10**5*(5*s)**222+B('1e-27')*(s/B('.15'))**222
cost=250*56*B(56).sqrt()*fr(B('1.005')/B(56).sqrt())
assert cost<B('1e-27')
assert B(100)*5*B('1e-27')/B('.74')<B('1e-23')
assert (68*pi).exp()*B('1e-23')<B('1e71')
assert J*B(J).sqrt()*(1+B(J)/B('108.5'))*fr(B('1.02')/B(J).sqrt())<B('1e-180')
assert B('.207')*(B('.021')/B('.04'))**222<B('1e-62')
print('PASS lifted short chart tail and weighted complex defect',tail.str(8),cost.str(8))
# Higher chart. Spatial coefficients for j <= 641 by Section 591.
D=B('1e19')
a=C(B('.957504','.001'),B(0,'.001'))
c=a.tanh();b=a.sinh();g=a.cosh();d0=2*c*(a*g-b)+(c*c-3)*a*b
assert abs(d0)>1
assert 1-(-4*a.real+B('.051')).exp()>B('.9')
v=B(641)/642*B('.05')
assert v-(B('.05').exp()-1-B('.05'))>B('.04')
assert B('.04')*B('.9')*10**5>1000
w=200/D
assert 10**11*(2*w*w/(1-w)+32*12800/(D-12800))<1
assert B('.051').exp()<2
assert (8*D*10**5)**2*1004<M
assert 2*R*1004<B('.001')
print('PASS all-order shifted recurrence and long-chart ratios')
# End chart and frame comparisons.
m0=B(10**7)
assert B('.207')*(3/(B('.04')*m0.sqrt()))**222*m0**3<B('1e-300')
assert 200*D**641*B(factorial(642)).sqrt()*(3/B(M).sqrt())**642*B(M)**3<B('1e-3000')
ratio=2/(B('.038')*m0.sqrt())
assert 2*10**5*ratio**642<B('1e-1100')
assert B(4)**(-500000)<B('1e-1100')
assert 100*(2*D*B(1002).sqrt()/B(M).sqrt())**642<B('1e-3500')
assert B('1e35')*m0**B('2.5')*B('1e-1100')*2**219*2<B('1e-975')
assert B('1e35')*M**3*B('1e-3500')<B('1e-3299')
assert B('1e35')*M**3*B('1e-4008')<B('1e-3800')
print('PASS finite chain, bridge, all-order charges')
# A single large coefficient for j <= 29.
assert 2*(20*B('1.51')+pi*B('3.01')).exp()<B('1e19')
assert 30*30*10**19*4*10**72 <10**98
# Interval summation of the three ranges of q and W. The final term is
# a geometric tail for q. For W include falling-ratio factors separately.
def p(j):
    if j<30:return 2*B(20)**j*10**(98+13*j)/factorial(j-1)
    if j<220:return 2*B(20)**j*(B(10)**(301+13*j)+B(10)**(-2900+62*j))/factorial(j-1)
    return B(10)**(350+63*j)
def y(j):return p(j)*comb(j-1,11)*factorial(11)/B('1e33')
assert 2*B('4.5e9')*factorial(246)/factorial(236)>10**33
delta=B(2)**-235
assert 5*10**63*delta<B('.5')
def tail0(a,f,sub,der):
    return sum(f(j)*a**(j-sub-der)*((j-sub) if der else 1)*(1+(j==220)) for j in range(15,221))
err=tail0(delta,p,11,0)
h=B('1e-110'); s=B('1e-170')
assert err<10**20
assert tail0(h,p,11,1)<1
assert tail0(h*1000,y,12,0)<1
assert tail0(h*1000,y,12,1)*h<B('1e-15')
assert tail0(s,y,12,1)<1
print('PASS collar remainder, both parity orientations',err.str(8))
print('PASS 1e-110 derivative and density, 1e-170 density derivative')
