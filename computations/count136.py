"""Constants for the black-box lower bound and the K+1 forecast sampling tolerances."""
from fractions import Fraction as F
assert __debug__
# (D+.18/M)*K<1.05 on first branch, <.114 on second branch
assert 4200*(F('.977')/4096+F('.18')/21000)<F('1.05')
assert F('6.78')/60<F('.114')
# half the height is still sufficient, e<3
assert (19/F('1.05'))**270>10**10
assert (19/(3*F('.114')))**270>3*10**10
for a,C,r,u in [(60,23400,'.036',F(1,36)),(80,24010,'.035',F(1,36)),(100,30010,'.028',F(1,30))]:
    x=F('.18')*4096/(F('.977')*max(21000,270*a))
    assert x<F(r)
    assert F('1.03')*u*C*F(r)**2<F('.93')
    assert F('1.03')*C*u/F('.93')*(F('.33')*21000/a)**2<3200**2
    assert F('1.03')*C/10**6/u<F('.93')
    assert F('1.03')*u*3*F('.33')<F('.10')
    print('a, scaled reference and observation bases',a,F('1.03')*u*C*F(r)**2,F('1.03')*C/10**6/u)
assert 2*3200/F('2.71')<1235*2 # e>2.71 and log(10)>2
assert 30010*(F('.33')/6)**2/(F('2.71')**2*30)<F('.42')
assert 5*F('.93')**270<F('.95')**270
assert 2*F('.95')**370<F('1e-7')
assert F('.95')*F(371,370)**14<1
print('PASS lower example amplitudes, corrected alias bases and recurrence envelope')
