"""Power comparisons only. All exponents measured in P units.
This checker does not certify a physical orbit or the seed identification.
"""
from fractions import Fraction as F
assert __debug__
# P>2^4096. Named numerical multipliers defining the fixed scales fit inside P.
assert 57344*(1+2**200)*16<2**4096
assert 10*2**101<2**4096
assert 100*(1+2**200)*2**10<2**4096
for t,l,inp,wk,out,disk,last,exitp,lip in [
    (30000,82000,45300,75300,51600,30300,81900,51600,120),
    (11000,36000,16940,27940,23650,12100,35200,23100,110)]:
    assert wk-inp==t and l>2*t+1 and 10000<t
    assert inp*2-3*t>10 and 2*wk-5*t>22
    assert lip>=102 and out>inp+lip+6001
    # At least one P power left for constants, and the small graph tails are separate.
    assert 3+600+wk+lip+2<3*t
    assert t+1+1-l < -out and 1-l < -out-t
    assert 1+disk-l+1 < -exitp
    assert 1+2*61-61*t//2 < -exitp-2
    assert 11-l < -last < -exitp
    assert -exitp+3*t//2+4 < -22
    assert 2*t>=20000 and 2**118 < 2**4096
    print('site, analytic start',t,l,'delayed exponent',inp+lip-out,'matching margin',l-disk-1-exitp)
d=F(1,2**78)
delta=d*d/8
assert delta==F(1,2**159)
assert (delta-delta**2/2)*2**159*(F(7,4)+d)>F('1.75')+F('.99')*d
assert F('.015')+43*F('.64')/16==F('1.735')
assert F(1,2**54)>0 and 3*F(1,2**57)+2*F(1,2**100)<F(1,2**55)
assert 12*(160+82000)+72+2 < F('.99')*d*2**4096
print('PASS scaled constants, harmonic price and logarithmic slack')
