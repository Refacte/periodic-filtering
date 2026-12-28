"""Independent scalar inequalities, exact decimal check, direct small-order convolution."""
from flint import arb as B,acb as C,ctx
from pathlib import Path
from fractions import Fraction as F
import nodes120 as ns
from branch120 import model,solve,node
import re
if not __debug__:raise RuntimeError
ctx.dps=100
W=B('.00265')
h=-(1-B('.00015')).log()
# Shift on the full spatial disk, not only on real arguments.
r=B('.00017')
D=(1-2*(1-r).log())/(1-2*h)
d=(-2*(1-r).log()+2*h)/(1-2*h)
assert (h+W*W)*D*(h*D).exp()<r
assert (h+W*W)*2/(1-r)/(1-2*h)*(h*D).exp()<B('.001')
assert (h+W*W)*(d+D*((h*D).exp()-1))+W*W<h-B('.00014')
ratio=1/B('1.00014')**1001
assert ratio<B('.87')
assert 1+B('2.4')*W**2+B('1.75')/4096+B('.05')/2450<B('1.002')
assert 4*B('.15')*(W/B('.026'))**642<B('1e-620')
assert 2*B('2e5')/(1-B('1.002')*ratio)<B('4e6')
b=B('4e6')*(W/B('.0259'))**2002
assert b<B('1e-1950') and 3*B('4.68e10')*b<B('1e-1938')
print('PASS analytic positive-mesh chart, framed remainder',b.str(6))
# Real root uniqueness, with exponential prefactor removed.
a=B('.959')
assert a+B('.06')<B('1.02')
assert B('.95')+B('.95')**3*B('.94')**2/6>1
assert a*(a*B('1.06')).cosh()-1<B('.5')
assert 4*B('1.2').exp()*8<10000
assert B('1.187')/B(21000).sqrt()<B('.0082')
assert B('.131')*(W/B('.026'))**1032<B('1e-1015')
assert 100*B('1e-880')+B(10)**11*B('1e-780')**2<B('1e-876')
assert B(10)**11*B('1e-780')<B('.1')
print('PASS real monotonicity and nonlinear block allowances')
rows=Path('shoot120.log').read_text().splitlines()
out=[s[10:-1].split(' +/- ') for s in rows if s.startswith('endpoint [')]
assert len(out)==2
for (c,r),v in zip(out,['.03844064285697150608790227404979929957','.02864476781544791410751037029922809426']):
    assert abs(F(c)-F(v))+F(r)<F('1e-38') and F(r)<F('1e-850')
print('PASS decimal endpoint checks')
m=model()
ctx.dps=270
for j in (0,1,145,192,384):
    z=node(j,768,B('.00015'))
    x,b,h=solve(z,m,225)
    A=ns.raw(z,x,43)
    T=ns.raw(z,x,43,True)
    assert all(a.overlaps(t) and a.rad()<B('1e-148') and t.rad()<B('1e-148') for p,q in zip(A,T) for a,t in zip(p,q))
    rad=B('.0082')
    Y=ns.compose(z,b,h,A,rad)
    scale=64*rad*(b/(h*T[1][2]*64**3)).sqrt()
    for row,out in zip(T,Y):
        ans=[C(0)]*44
        for i in range(1,44):
            a=row[i-1]*scale**i
            for k in range(0,(43-i)//2+1):
                ans[i+2*k]+=a
                a*=(-i*b-k)*rad**2/((k+1)*h)
        assert all(v.overlaps(w) and v.rad()<B('1e-145') and w.rad()<B('1e-145') for v,w in zip(ans,out))
print('PASS direct sums and binomial composition through 43 at five nodes')
