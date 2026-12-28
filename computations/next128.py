"""What accuracy would suffice at order 262? No assertion about the remaining 188 nodes."""
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
from flint import arb as B,ctx
import io,contextlib
if not __debug__:raise ValueError
with contextlib.redirect_stdout(io.StringIO()):
    import transfer128 as tx
assert tx.n==262
ctx.dps=140
k=261;M=21000;J=2450
r=B('6381510e-12')
f=(2*B.pi()**2)**k/(factorial(k-3)*226*227*B('4503063780.4878928094','1e-8'))
amp=f/r**k
def charges(g,cap,source,spatial,disk):
    g=B(g)
    eta=(B(M)/J)**(k+5)*source*M*(B(spatial)/(B(disk)*B(M).sqrt()))**2002
    assert 9*eta<B('1e-56') and 18*eta*10**13<B('1e-600')
    c=18*(k+1)*88008/B('.81')*eta*f*4096**k
    l=f*4096**k*B(cap)/g**k/((g/(4096*r))**429-1)
    return c,l
p,q=charges('1.08','1e-51',10**9,'1.156','.0259')
c,l=charges('1.102','2e-56',2,'1.155','.02598')
assert p>12 and q>55 and c+l<B('1.01e-9')
assert tx.center262>B('25.96') and tx.center262<26 and amp<B('7.542e1167')
price=tx.price(B('1e-1180'),B('1e-1176'),B('1e-1176'))+B('.501')*B('6.8e-1167')
assert price<B('3.429e-1167')
assert B('25.96')-amp*B('3.429e-1167')-c-l>B('.10')
print('262 comparison, original cutoff and alias',p.str(10),q.str(10))
print('262 with stronger 124 assumptions, cutoff and alias',c.str(10),l.str(10))
print('262 with additional data, charge and lower bound',price.str(10),(tx.center262-amp*price-c-l).lower().str(10))
# Called by the exact reader after it has validated the actual refinements.
def partial(D):
    R,F,d2=map(max,zip(*D))
    assert len(D)==27 and R<Q('1e-1180') and F<Q('1e-1176') and d2<Q('8.67e-1168')**2
    print('PASS 27 refined log inputs meet these comparisons, 188 unverified')
