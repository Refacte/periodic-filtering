"""Rational adversarial checks for 137, and rate and domain margins for 138."""
from fractions import Fraction as F
def test(p):
    if not p: raise ArithmeticError()
# Third obstruction on one of the removed segments, missed by the endpoint germs.
R=F(1001,1000)
test(1/(2-R)<2)
test((1/R)**101-F(1,100)>0)
test(4<101-2 and 64<100 and 1<=100/4)
print('PASS extra pole defeats both tests at k=100 without full segment conditions')
z=F(2)
# Geometry110 B = 2R + (1 + 2eta)(l+5), l >=10R+100, eta=1/8
test((F(1,5)+F(5,4))*F(5,4)<2)
test(F(1,100)*F(1,8)>F(1,1000))
# Difference quotient and first contact
test(F(1,2)/27>F(1,100))
test(z**256>10**5*800)
c,p,r,alpha,nu=[z**-i for i in (12,24,18,54,90)]
test(100**2*alpha/p<F(1,10000) and 40**2*alpha<F(1,100))
test(2**2*c<F(1,100) and c/4-20*p>c/8)
print('PASS revised 1/8 collar and strong graph membership condition')
for a,b in [(160,340),(116,245)]:
    d=z**(-a);tau=40*d;e=d*d/4;delta=e/2;R=1+delta
    test(tau<min(nu/2,nu*r/6,c/2-20*p))
    test((R**2+1-d*d)/2<=1-e)
    test((1-e)/R+4*e/10000+e/100<(1-e/2)/R-e/4)
    test(z**b*delta/4>=256)
    # For M >= 2^1024, Y >= M^45, T = M^45.
    M=z**1024
    test(r*M**5>1 and alpha*r*M**5>3 and alpha*M>3)
    test(z**b*M**5 > 4*8192*20)
    test(32+64/delta**2/M**45 < z**b*4503000000)
    test(z**(-100)*M**19>1000)
    print('PASS width exponent',a,'and normalized contour allowance',int(z**b*delta/4))

