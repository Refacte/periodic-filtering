"""Rational last step of the constructive test in Section 344.
Input data are proven bounds for the lifted observable on the specified
thickening. This routine never infers such a bound from fitted coefficients.
"""
from fractions import Fraction as F

def tail(b,M,sigma,delta=None):
    b,M,sigma=map(F,(b,M,sigma))
    if min(b,M,sigma)<=0:raise ValueError('positive collar data required')
    lim=min(sigma*sigma/2,b*sigma**3/(4*M),F(1))
    if delta is None:delta=lim*F(9,10)
    delta=F(delta)
    if not 0<delta<lim:raise ValueError('invalid slit radius')
    m=-(-3//delta)
    A,B=(1+delta).as_integer_ratio()
    P,Q=(48*M/b).as_integer_ratio()
    def wins(n):
        return Q*A**n>P*n*n*B**n
    lo,hi=m-1,m
    while not wins(hi):
        lo,hi=hi,2*hi
    while lo+1<hi:
        k=(lo+hi)//2
        if wins(k):hi=k
        else:lo=k
    if not (hi*delta>=3 and wins(hi) and (hi==m or not wins(hi-1))):
        raise ArithmeticError('invalid cutoff')
    return hi,delta

if __name__=='__main__':
    # f(p)=-p + p^2/4 has f'(0)=-1, and |f|<4 when dist(p,L)<=1/2.
    n,d=tail(1,4,'1/2')
    print('PASS model f=-p+p^2/4, cutoff',n,'delta',d)
    try:tail(1,4,'1/2','1/8')
    except ValueError:print('PASS rejected oversized collar')
    else:raise ArithmeticError
