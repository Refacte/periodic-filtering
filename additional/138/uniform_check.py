"""Exact checks on the sufficient constants of Uniform.md.
No finite grid is used to infer a continuum statement.
"""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
a=F(1,2**17)
L=2**17
assert 512*(a+F(1,L))**2 <= F(1,131072)
assert a+F(4,L) < F(1,16384)
assert 8*F(1,131072) == F(1,16384)
assert F(40,16384) < F(1,256)
assert 3*64*40**2==307200 and 307200*8**2==19660800
assert F(307200,16384**2)<1
assert 8*(35+24*2**4)==3352
assert F(4,5)-F(6,32) > F(1,2)
assert (1-a)*(1-F(1,L))**4 >= F(4,5)
assert (1+F(1,L))**4/(1-a) <= 2
# exp(1+a) <= exp(1)/(1-a) < 3, since the series tail
# beginning at the third term 1/6 is at most (1/6)/(1-1/4).
assert (F(5,2)+F(1,6)/(1-F(1,4)))/(1-a)<3
# sup bounds for the central cell.
assert 4*(F(1,8)+2)<16 and 4*F(1,8)<8
assert (2+F(12,32)+4)/8<16
# Exp(7/10) > 2 from the cubic truncation.
t=F(7,10)
assert 1+t+t**2/2+t**3/6>2
assert 1+6*257*256==394753
assert 4*25*t < F(2**25,394753)
assert F(4,2**25) < F(1,394753)
assert 1+F(32,12)==F(11,3)
# Sharp offset and the strict adverse case at offset two.
assert F(2,3)**4>F(3,16)
z=1-F(2,100)
assert 1+4*z+10*z**2+20*z**3 > 33
assert 35*F(50,49)*F(11,4) < 99 == F(3,16)*33*16
for t in map(F, range(6)):
    assert F(11,4)-t**5-(1-t)*(1+t)**4==3*(t-F(2,3))**2*(t+1)**2+F(5,3)*(t-F(1,2))**2
print('PASS regular and terminal constants, shell threshold, parity bound and sharp cap arithmetic')

