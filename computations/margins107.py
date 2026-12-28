"""Rational checks of the margins in Sections 439--443, 451, 460.
Elementary alternating arctangent bounds and positive Taylor sums only.
"""
from fractions import Fraction as F
from math import factorial
def lower_exp(x,n=32):
    assert x>0
    return sum(x**i/factorial(i) for i in range(n+1))
def upper_exp(x,n=32):
    assert 0<x<n+2
    return lower_exp(x,n)+x**(n+1)/factorial(n+1)/(1-x/(n+2))
def atan(u,n):
    x=F(1,u)
    return sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n))
def main():
    # Machin's identity, 4 arctan(1/5) - arctan(1/239) = pi/4
    pi0=16*atan(5,24)-4*atan(239,25)
    pi1=16*atan(5,25)-4*atan(239,24)
    assert 3<pi0<pi1<4
    # a=4 alpha_0, tanh(a/2)=a/4; use e^a vs (4+a)/(4-a)
    a0,a1=F('3.830016'),F('3.830017')
    assert (4-a0)*lower_exp(a0)>4+a0
    assert (4-a1)*upper_exp(a1)<4+a1
    assert a0>pi1
    assert F('24.0647')<2*pi0*a0 and 2*pi1*a1<F('24.0648')
    def s(p,ex):
        return p*(1-1/ex(3*p/2))/2
    lo,hi=s(pi0,lower_exp),s(pi1,upper_exp)
    assert F('1.55668540625')<lo<hi<F('1.55668540627')
    assert 2*lo>F('3.11')>F('3.1')
    m=12
    lam=F('.49')
    c=F('3.1')
    assert F(1,m)<lam
    # m*e*exp(-m*lambda)/c and the derivative correction
    assert m/(c*lower_exp(m*lam-1)) < F('.030') < F(1,30)
    assert lower_exp(m*lam)>30
    assert lam<F(1,2)
    print('PASS 3.830016 < 4 alpha_0 < 3.830017, 24.0647 < 2 pi a < 24.0648')
    print('PASS 1.55668540625 < S < 1.55668540627, 3.1 < 2S')
    print('PASS m=12n normalized tail root below .030 and derivative correction below 1/30')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main()

