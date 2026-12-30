"""Exact scalar checks for the two-step parity proof."""
from fractions import Fraction as Q
from flint import arb,ctx
if not __debug__:raise RuntimeError('Enable assertions')
ctx.prec=160
L=arb(2400).log()
s=4/arb(2400).sqrt()
assert L>arb('7.78') and s<arb('.082') and L*s<arb('.636') and L*L*s<5
assert 1/(1-(1+L)/2400)<arb('1.01')
assert Q('.312')**2+Q('.082')**2<1
assert 1+Q('.51')**2<min(Q('1.123'),Q('.51')+Q('.625'))**2
assert (arb('1.123')*arb('.636')).exp()*arb('1.123')*arb('.51')<2*arb('.59')
assert Q('.59')*Q('1.01')*5<3
t=arb('.082')
assert L*L*(-L*t).exp()>10
assert 1-(6+arb(2)/2400)*t+5*t*t-(-L*t).exp()>0
assert 1-(1-arb('.625')*t)*(-arb('.625')*arb('.636')).exp()<arb('.37')
assert Q(2,2400)<Q('.009')*(Q('.688')**2-Q('.37'))
assert Q(2)<4*(Q('.991')**2-Q('.37'))
assert 6**4<2400**3 and 16*Q('.625')**2+9==Q('15.25')
assert Q('.054')**2==4*Q('.000729') and Q(16,2400)<Q('.946')
print('PASS parity proof constants and Jensen comparison')
