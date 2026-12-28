"""Scalar margins for the folded Hardy comparison, including sign of correction."""
from flint import ctx,arb as F
from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):
    from adverse126 import b
if not __debug__: raise ValueError
ctx.dps=150
s=F(2)**-236
d=11292565130734167556778052681891166502-250
a=F('.6642204').union(F('.6642250'))
B=F(1).union(1+F('1.023e-34'))
t=B/(2*a)
assert F('.75')<t<F('.76')
c=F('6.3262e28')*s**11/(132*b)
C=F('6.3266e28')*(11*s).exp()*s**11/(132*b)
r=F('.76')
assert C<F('1e-760')
assert (B-2*a*F('.75'))>F('.003') and (B-2*a*r)<F('-.009')
assert (1/(1-r)+2/(1-r)**2+2/(1-r)**3)*4<1000
D=F('6.327e28')*(2*s)**11/(11*b*s)
assert D<F('1e-689')
assert D/(1-r)**2<F('1.74e-688')
assert 2*F('1.74e-688')*(1+F('1e685'))<F('.0035')
assert 1/(1-r)**2<18 and (1+r)**2<4
assert (1+F('.95'))**2*F('.01')+F("1e-10")<F('.05')
assert 500*1000<F(10)**8 and d>10**35
assert d*2<F('1e39') and F('1e39')<F(10)**680
lo=F('.75')*(1+F('.75'))*(1-r)*c*(-d*s).exp()/(1-r*(-d*s).exp())
hi=r*(1+r)*C
print('difference from simple price, before truncation term',lo.str(12),hi.str(12))
print('PASS curvature, root interval, truncation and Toeplitz slack')
assert lo>F('4.69e-765') and hi<F('4.79e-765')
assert D/F(249).sqrt()<F('1e-690')
assert F('.75')*F('1.40e-108')-F('2e-690')>F('1e-108')
assert t>F('.7527') and t<F('.7528')
l=F('.7527');u=F('.7528')
assert B-2*a*l>F('1e-6') and B-2*a*u<-F('1e-6')
l0=l*(1+l)*(1-u)*c*(-d*s).exp()/(1-u*(-d*s).exp())
u0=u*(1+u)*C
print('refined difference',l0.str(10),u0.str(10))
assert l0>F("4.7154e-765") and u0<F("4.7167e-765")
print('PASS conservative correction 4.715e-765 to 4.717e-765')
