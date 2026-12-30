"""Independent forward adjoint check of all 245 rounded ordinary prices."""
from math import isqrt
from pathlib import Path
from fractions import Fraction as F
from flint import arb, ctx
ctx.prec=160
if not __debug__:raise RuntimeError
def up(x,y):return (x+y-1)//y
S=10**24
P=10**38
E=S*866//10**8
c0=S*35//10000+E
c1=S*23//1000+E
def entry(j,c):
    # 1+Re(z)/2-|z|^2/5, with |z-j eps|<.000192 and |z|<=6e-6(j+32).
    g=10**14+59*j*c*5-192*10**8//2-36*20*(j+32)**2
    size=up(10**38,(j-32)*g)
    root=isqrt(size)+1
    assert root*root>size
    w=150001000+up(root,8200)
    return S+E+up(w*size,10**8), E+up(361*size,500)
def check(c):
    # Dual weights on site j, starting with (1,0). Upper and lower
    # adjoints enclose the unrounded state propagation on the fixed matrices.
    x=X=P
    y=Y=0
    lo=hi=0
    for j in range(2450,21000):
        lo+=x+y
        hi+=X+Y
        a,b=entry(j,c)
        x,y=(a*x+c0*y)//S,(b*x+c1*y)//S
        X,Y=up(a*X+c0*Y,S), up(b*X+c1*Y,S)
    # One rounding in each component after each update in the primal.
    # The same gain sum multiplies the largest possible local roundoff.
    def price(v):return 254100001+up(v*1351*59087,1000*P*S)
    return price(lo*(1087*S//1000)),price(hi*(1087*S//1000+1))
lines=Path(__file__).with_name('prices.csv').read_text().splitlines()
assert len(lines)==245
for i,row in enumerate(lines):
    idx,c,actual=map(int,row.split(','))
    assert idx==i
    v=(2*i*arb.pi()/489).cos()*10**6
    assert v>c and v<c+2
    lo,hi=check(c)
    assert lo==actual==hi,(idx,lo,actual,hi)
print('PASS 245/245 ordinary prices by forward adjoint with directed error propagation')
