"""Independent outward checks for the elementary lookahead parity estimate."""
from fractions import Fraction as Q
from flint import arb, ctx
if not __debug__:
    raise RuntimeError("Enable assertions")
ctx.prec=192
def ball(z):
    q=Q(z)
    return arb(q.numerator)/q.denominator

L=arb(700).log()
s=(arb(8)/700).sqrt()
assert L>6 and s<ball('.107') and L*s<ball('.701') and L**2*s<ball('4.59')
assert 1/(1-(1+L)/700)<ball('1.02')
assert 1+4/arb(700).sqrt()<ball('1.152')
assert 2*Q(2)/Q('.688')<6
assert Q('.312')**2+Q('.107')**2<1
assert 1+Q('.455')**2<min(Q('1.10'),Q('.455')+Q('.65'))**2
assert (ball('1.10')*ball('.701')).exp()*ball('1.10')*ball('.455')/2*ball('1.02')*ball('4.59')<ball('2.56')
assert Q('2.56')<4*Q('.65')
t=ball('.107')
assert 1-(5+ball(2)/700)*t+4*t*t-(-L*t).exp()>0
assert L**2*(-L*t).exp()>8
assert 1-(1-ball('.65')*t)*(-ball('.65')*ball('.701')).exp()<ball('.412')
assert Q('1.152')/700<Q('.027')*(Q('.688')**2-Q('.412'))
assert Q('1.152')<Q('2.16')*(Q('.973')**2-Q('.412'))
assert Q(6)**4/700**3<Q('.001')
assert 8*Q('.65')**2+2*Q('2.16')+Q('.001')<8
assert Q('1.75')/Q('.0025')==700
assert 4*Q('.0025')==Q('.10')**2
# At k=3 only the base is used.  At k=5 take j=0 and i=2.
assert Q(6,700)<Q('.9')
assert Q(8,700)+2*Q('.312')+Q('.0017')<Q('.64')<Q('.9')
print("PASS elementary lookahead parity, including both boundary indices")

assert Q(2,700)<Q('.048')*(Q('.688')**2-Q('.412'))
assert 2<Q('4.05')*(Q('.952')**2-Q('.412'))
assert 8*Q('.65')**2+2*Q('4.05')+Q('.001')<12
assert Q(12,700)<Q('.90')
print('PASS unconditional two-step bound 12q for q at most 1/700')
