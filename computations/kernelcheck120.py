"""Second spatial coefficient from the first two regular equations."""
from chain117 import unpack
from transpose118 import inp
from flint import arb as B
if not __debug__:raise RuntimeError("enable assertions")
data,rows=unpack(inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'))
a=data[0][0]
ell=data[4][0]
r=(-4*a).exp()
c=a.tanh()
g=a.cosh()
b=a.sinh()
A=1/c
s,t=[((a*(1+e*A))**2)*(e*a).exp()/2 for e in [1,-1]]
f=a*(b+A*g)-A*b
h=(s-t)/2-A*f
v=(1-r)*(a*g+(2+c)*a*b-b)-4*a*b
e=(1-r)*((s+t)/2+(2+c)*h-f)-4*h
assert v< -1 and ell>0
C=-ell**2*e/v
assert abs(C-B('.22104913288491'))<B('1e-14')
assert rows[0][2][0].is_zero() and C.overlaps(rows[1][2][0])
assert rows[0][1][0].overlaps(A*ell) and rows[1][1][0].overlaps(ell)
print('PASS first two spatial coefficients, second width zero')
print('v',v.str(10),'second center',C.str(16))
