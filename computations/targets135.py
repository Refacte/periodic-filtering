"""Work estimates for a possible future degree-2351 calculation.
No new measurements. The count model fixes the center, permits selected
measurement prices to drop to zero, and retains the other prices.
"""
from pathlib import Path
from math import factorial
from flint import arb as B,ctx
from docket134 import read
assert __debug__
ctx.prec=180
r=B(59)/10**7
k=370
W=(2*B.pi()**2)**370/(factorial(369)*B('4503063780.4878928094','1e-8'))
alias=W*sum(B(c)*(4096/B(g))**k/((B(g)/(4096*r))**489-1)
    for g,c in [('1.67','1.4e-45'),('1.22','1e-155'),('.977','2e-240')])
wall=B('.2')*21000*(B('1.155')/(B('.03076')*B(21000).sqrt()))**2352
spatial=W*4096**k*(B(21000)/2450)**(k+5)*wall*18*88008/B('.81')*B('1.001')
held=W*4096**62*r**489/(1-r**489)
assert held<B("1e-2000")
assert alias<B(".005557") and spatial<B(".007244")
factor=W/r**370*B('1e-1615')
print('alias, spatial, held',alias.str(10),spatial.str(10),held.str(8))
def arb(q):return B(q.numerator)/q.denominator
d=read(Path('circle134'),489,2351)
costs=[arb(v[2])*(1+(i>0))*10**1615/489*factor for i,v in d.items()]
costs.sort()
assert all(a<b for a,b in zip(costs,costs[1:]))
c=B('1.000001')
tau=(1-B(349)/373)*c+B(349)/373*B('17.87581622')*(226*227)/(367*366)
for label,lower,j,goal in [('sign',0,80,'1.2175'),('reserve',c,70,'1.0365'),('fixed factor',tau,4,'.05008')]:
    a=B('6.74201689')-alias-spatial-held-lower
    assert B(goal)*factor<a
    assert sum(costs[:j])<a<sum(costs[:j+1])
    print(label,'budget',a.str(10),'mean in 1e-1615', (a/factor).str(10),
          'max retain',j,'min upgraded',245-j,'last two costs',sum(costs[:j]).str(10),sum(costs[:j+1]).str(10))
print('PASS conditional work model only')
