"""First-open-order design only. No new trajectories. Run from this directory."""
from fractions import Fraction as Q
from math import factorial
from flint import arb as B,ctx
import read135 as old
assert __debug__
d=old.load(489,2351,old.P("circle134"))
mean,_=old.stats(d,489)
ctx.prec=290
c=B('4503063780.4878928094','1e-8')
k=370
W=(2*B.pi()**2)**k/(factorial(k-1)*c)
wall=B('.2')*21000*(B('1.155')/(B('.03076')*B(21000).sqrt()))**2352
spatial=W*4096**k*(B(21000)/2450)**(k+5)*wall*18*88008/B('.81')*B('1.001')
gauge=W*B('.15444')/(B(k+1)**B('1.5')*B('.20289')**(k+1))
assert spatial<B('.007244') and gauge<B('1e-15')
print('G370 spatial and gauge upper',spatial.str(12),gauge.str(6))
disks=[(B(g)/4096,B(t)) for g,t in [('1.67','1.4e-45'),('1.22','1e-155'),('.977','2e-240')]]
def price(N,n):
    r=B(n)/10**9
    assert k<N and r<B('.000006381510')
    a=W*sum(t/g**k/((g/r)**N-1) for g,t in disks)
    held=W*4096**62*r**N/(1-r**N)
    assert held < B('1e-2600')
    return W/r**k,a,spatial+gauge+held+a
gain,alias,fixed=price(489,5900)
assert alias<B('.005557') and fixed<B('.013')
assert B('27.99524683')<gain*old.number(mean)<B('27.99524684')
print('489 original alias, total except measurement',alias.str(10),fixed.str(10))
order=sorted(range(245),key=lambda i:(-d[i][2]*(1 if i==0 else 2),i))
def remain(n):return gain*old.number(sum(d[i][2]*(1 if i==0 else 2) for i in order[n:])/489)
assert remain(166)<B('6.565') and remain(165)>B('6.661')
assert Q('6.64')-Q('6.565')-Q('.01')-Q('.013')==Q('.052')>Q('.047')*Q('1.000001')*Q(349,373)
print('retained charges after 165 and 166',remain(165).str(12),remain(166).str(12))
print('order for refinement (indices 0..244)')
for j in range(0,166,20):print(*order[j:min(166,j+20)])
E=B('5.066e-1615')
assert old.number(mean)<E
for N,n,t in [(489,5957,'1.419'),(490,5984,'.270')]:
    w,a,F=price(N,n)
    assert w*E+F<B(t)
    if N==489:assert w*E<B('.799') and a<B('.612')
    print('N, radius in nanounits, observation, aliases, all',N,n,(w*E).str(10),a.str(10),(w*E+F).str(10))
A=W*E
D=W*sum(t/g**(k+488) for g,t in disks)
rr=((k*A/(488*D)).log()/858).exp()
low=A/rr**k+D*rr**488
assert low>B('7.60')
print('N<=488 minimized lower envelope at cap',rr.str(12),low.str(12))
print('PASS design inequalities only, the refined center and new errors are unknown')
