"""Exact rational helper for the determinant estimate in Startup102.md.
Python 3. Reuses the analytic input bounds of Sections 322-324 as hypotheses.
"""
from fractions import Fraction as Q
from math import factorial

def require(test):
    if not test:
        raise ArithmeticError('failed rational check')

def trunc(x,j):
    return sum(x**k/(factorial(k)*(k+j+1)) for k in range(j%2,20,2))

def exp20(x):
    return sum(x**k/factorial(k) for k in range(20))

def tail(x):
    require(0<x<=Q('2.4'))
    return x**20/factorial(20)/(1-x/21)

if __name__=='__main__':
    lo,hi=Q('.957'),Q('.958')
    c,d=Q('.74'),Q('.75')
    require(exp20(2*lo)*(1-c)>1+c)
    require((exp20(2*hi)+tail(2*hi))*(1-d)<1+d)
    s,t=Q('1.15'),Q('1.17')
    u,v=Q('.34'),Q('.36')
    w,y=Q('.42'),Q('.44')
    for j,(a,b) in enumerate(((s,t),(u,v),(w,y))):
        require(a<trunc(lo,j) and trunc(hi,j)+tail(hi)<b)
    C=Q('2.4')
    require(sum(C**k/factorial(k) for k in range(0,20,2))+tail(C)<Q('5.6'))
    require(2*Q('1.12')*Q('5.6')<13 and Q('2.3506')<C)
    print('PASS rational boxes for tanh, S and its first two derivatives, cosh(2.4)')
    d10=-(3-c*c)*hi*v+2*s+2*c*(lo*w+u)
    d20=-(3-c*c)*hi**2*y/2+2*lo*u+s+2*c*lo*w
    d01=-2*d*t-2*v
    d11=-2*d*hi*v-2*(hi*y+v)
    require(d10>Q('2.552') and d20>Q('1.900') and d01>=-Q('2.475') and d11>-Q('2.081'))
    odd=Q('2.552')*Q('1.34')-Q('2.475')
    even=Q('1.900')*Q('1.34')**2-Q('2.081')*Q('1.35')+s-Q('2.475')*Q('.12')
    require(odd>Q('.944') and even>Q('1.455'))
    require(odd-13*Q('.008')>Q('.83') and even-13*Q('.008')>Q('1.35'))
    print('PASS determinant lower bounds above .83 and 1.35 in the odd and even units')
