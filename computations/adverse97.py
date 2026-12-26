'''Finite controls on the volume estimate and on the endpoint-regular recurrence.'''
from itertools import combinations
import jets97 as a
from pathlib import Path
from flint import arb as D,ctx
def need(g):
 if not g:raise ArithmeticError
count=0
for m in range(2,7):
 k=2*m
 for S in combinations(range(3*m),k):
    j=m-len(set(S)&set(range(m)))
    cost=2*sum((k-1-i)*(n-i) for i,n in enumerate(S))
    need(cost>=m*(m-1)*j)
    need(2*sum((k-1-i)*n for i,n in enumerate(S))==cost+sum(i*(i-1) for i in range(k)))
    count+=1
print('PASS',count,'volume subset and exponent checks')
# Compare the two independent finite recursions at exact parameter inputs.
base=Path(__file__).resolve().parent
old={};new=vars(a).copy()
src=(base/'jets96.py').read_text().split('if __name__')[0]
need(src.count('return True')==1)
exec(src.replace('return True','return X,z'),old)
src=(base/'jets97.py').read_text().split('def cover')[0]
need(src.count(' return n\n')==1)
exec(src.replace(' return n\n',' return y\n'),new)
ctx.prec=2400
cnt=0
for p in ['.000001','.01','.1','1.1475','1.95','3.7','3.830016']:
 L=D(p)
 x,z=old['jets'](L,64)
 y=new['jets'](new['T'](L),64)
 for j in range(1,65):
    v=-x[j]/L**2*(1-z*z)**((j-1)//2)
    need(v>0 and v.overlaps(y[j].value()))
    cnt+=1
print('PASS',cnt,'rescaled signs against unscaled Arb coefficients')
for bad in (a.T(0).inv,a.T(-1).sqrt,a.T(a.P([0,0,1])).exp):
 try:bad()
 except ArithmeticError:continue
 raise ArithmeticError('missing domain rejection')
print('PASS three domain rejection controls')

# Delaying the polynomial selects later columns, with unchanged row weights.
from fractions import Fraction as F
y=[F(1,1-F(2,3)*F(-3,5)**i) for i in range(72)]
def residual(q,B):
 return sum(F(1,3)**i*sum(v*y[B+i+j] for j,v in enumerate(q))**2 for i in range(36))
for J in range(1,9):
 for d in range(1,15):
    q=[(-1)**j*(j+1) for j in range(d+1)]
    shift=residual([0]*J+q,0)
    need(shift==residual(q,J) and shift>0 and shift!=F(1,3)**J*residual(q,J))
print('PASS 112 padding identities with unchanged row weights')
