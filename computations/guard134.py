"""Constant-term branch guard for upper sites. No physical solver input."""
from flint import arb as B, acb as C,ctx
from fractions import Fraction as F
assert __debug__
ctx.prec=256
e=B('.001')
alpha=C(B('.957504',e),B(0,e))
chi=alpha.tanh()
s=alpha.sinh()
g=alpha.cosh()
u=alpha*s+(chi-2)*(alpha*g-s)
v=alpha*g-s+(chi-2)*alpha*s
assert abs(alpha)<1
assert abs(chi+2)<B('2.75') and abs(chi-2)<B('1.27')
assert abs(u)<B('.67') and abs(v)<B('1.03')
assert abs((chi+2)*v+u)>B('2.09')
q=B('.08')
W=1+q
assert W.sinh()<B('1.31') and W.cosh()<B('1.65')
assert W.sinh()/W<B('1.21')
assert W.sinh()/2<B('.66') and W.cosh()/3<B('.55')
assert q.exp()<B('1.084')
print('PASS critical rectangle and analytic derivative inputs')
fw=F('.084')*F('.67')+F('1.084')*F('.08')*(F('1.65')+F('1.27')*F('.55')+F('.66'))
ft=F('.084')*F('1.03')+F('1.084')*F('.08')*(F('1.31')+F('1.27')*F('.66')+F('1.21')+F('.66'))
assert fw<F('.32') and ft<F('.44')
loss=F('.08')*(F('.67')+F('1.03'))+F('2.83')*F('.44')+F('1.08')*F('.32')
assert F('2.09')-loss>F('.36')
assert max(F('1.03')+F('.44')+F('1.08'),F('.67')+F('.32')+F('2.83'))<=F('3.82')<F('.36')*11
print('PASS averaged determinant and inverse norm')
J,M,K=2450,21000,543
assert F(J+1,J)**K<F('1.25')
assert 3*F('1.25')*F('1e-10')<F('.0005')/M
assert 4+2*(M-J)==37104
assert 37104*F('1e-1018')<F('1e-10')
print('PASS first exit and all 18550 upper guard replacements')
