"""Finite-site sensitivity calculation for Sites126.md, using python-flint."""
from flint import arb as B, ctx
from math import factorial
if not __debug__:raise RuntimeError
ctx.dps=650
J=(35,108,178)
omitted={i%429 for j in J for i in (j,-j)}
assert not omitted.intersection({0,53,107,214})
p=[B(1)]+[B(0)]*428+[B(-1)]
for j in J:
    c=2*(2*B.pi()*j/429).cos()
    p[1]+=c*p[0]
    for k in range(2,len(p)):
        p[k]+=c*p[k-1]-p[k-2]
    p=p[:-2]
assert len(p)==424 and p[-1].contains(-1)
norm=sum(abs(a) for a in p)
assert norm<B('91.1')
ctx.dps=70
N=16384
cs=[(2*B.pi()*j/429).cos() for j in J]
peak=B(0)
for j in range(N+1):
    theta=B.pi()*j/N
    x=theta.cos()
    val=2*abs((429*theta/2).sin())
    for a in cs:
        val/=2*abs(x-a)
    peak=peak.max(val)
# On |w|=1, modulate by exp(-423i theta/2) and use Taylor with
# second derivative to bound a peak between samples.
cost2=sum((B(2*k-423)/2)**2*abs(a) for k,a in enumerate(p))
sup=peak+cost2*(B.pi()/(2*N))**2/2
R=B(2)**(-12)
rho=B('6381510e-12')
T=R/rho
d=B('.00015')/R
c=(B.pi()/8).cos()
x=1/(d*T)
y=d/T
local=sup*(1+T**(-2))**6/(1-T**(-858))*(1+x*x)*(1+2*c*x+x*x)/((1-y*y)*(1-2*c*y-y*y))
D=81
globalcost=B('1e-1120')*T**673*d**(-4)/D
t=B(10)**6*B(2)**(-229)/B(3).sqrt()
cap=(77000000+B('4.008'))*(B('4e-66')+t+B('1e-69'))+88008*(B('4e-66')+t+B('1e-60'))
g=B('.501')*B('1.4e10')*B(2)**(-229)+B(78000000)/(10**9-1)
b=B('4503063780.4878928094','1e-8')
A=2*B.pi()**2
C=A**250/(b*226*227*factorial(247))
shift=B('3.938')*B('1e-1120')*C/(D*rho**250)
upper=B('4e-55')*T**(-424)*d**4*C/R**250
assert peak<B("71.539") and cost2<1382714 and sup<B("71.546")
assert local<B("80.177") and globalcost<B('1.277e-56')
assert cap<B('1.4e-55') and g<B('.08')
assert cap+B('4.1')*globalcost<B('1.923e-55')
assert shift>B('40.15') and upper<B('8.353') and upper/T<B('.219')
for name,z in [('norm',norm),('sample max',peak),('second derivative',cost2),('sup',sup),('small before divisor',local),('disk',globalcost),('base',cap),('correction',g),('full cap',cap+B('4.1')*globalcost),('shift',shift),('pair upper',upper),('real pair upper if 424 sites generate more by reflection',upper/T)]:
    print(name,z.str(14))
