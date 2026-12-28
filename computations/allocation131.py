"""Optimistic lower counts in the original additive charge model with fixed mean target.
At a new center the transform has to be recomputed. No bound on attainable node errors is assumed.
"""
from fractions import Fraction as Q
from evidence131 import verify,P,price
from flint import arb as B,ctx
from math import factorial
assert __debug__
ctx.dps=90
d=verify(P("circle131"))
def ball(t):return B(t.numerator)/t.denominator
entries=sorted([((1 if i==0 else 2)*price(v),i) for i,v in d.items()],reverse=True)
assert len(entries)==215 and all(w>0 for w,i in entries)
left=[sum(v for v,_ in entries)]
for v,i in entries:
    left.append(left[-1]-v)
assert left[-1]==0
for t in ['2e-1236','1e-1237','1e-1241']:
    target=429*Q(t)
    j=next(j for j,v in enumerate(left) if v<=target)
    assert j==0 or left[j-1]>target
    print('mean target',t,'necessary count',j,'after',ball(left[j]/429).str(8))
    if j:print('before',ball(left[j-1]/429).str(8),'first',','.join(str(i) for w,i in entries[:min(j,6)]))
for k in [277,278,279]:
    factor=(2*B.pi()**2)**k/(factorial(k-3)*226*227*B('4503063780.4878928094','1e-8')*B("6381510e-12")**k)
    print('k',k,'amplification',factor.str(10),'current', (factor*ball(left[0]/429)).str(10),'mean for one unit',(1/factor).str(10))
print('PASS descending-order necessary redo counts in the additive price model')
