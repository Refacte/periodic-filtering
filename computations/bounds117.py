"""Scalar checks in the extension from a finite orbit to the 228-jet."""
from flint import arb as B,ctx
from math import factorial
if not __debug__:raise ValueError
ctx.prec=300
J=2450
M=2**17
a=B(2)**-18
r=B(2)**-24
D=B('.002')
U=B('.010')
assert a*J<B('.00935') and r*M<B('.00935')
assert B('1.001')*a*J<B('.0094')
# Time fixed point, quotient step and inverse square root.
x=B('.0094')*B('1.02')
assert 3+2*(B(J).log()+B('.022')+B('.011'))+J*B('1.02')*x/(2*(1-x))<B('.02')*J
assert (x+B(2)/J)/(1-x)<B('.012')
assert B('.98')**-1<B('1.02')**2
# A correction in the step quotient, Delta w <=1.03 a + 4.6/j^2.
assert (1+B('1.06')/(J-B('1.06'))*2)/(1-2*a*B('1.001'))<B('1.001')
assert (B('1.02')**2+B('.0094'))*B('1.002')<B('1.053')
assert (B('1.02')**2+B('.0094'))*B('2.01')<B('2.12')
inverse=1/(1-B('2.12')/J)
assert B('1.002')*B('1.001')*(1+4*B('1.02')**2/J)*inverse<B('1.03')
assert 4*B('1.02')**2*B('1.06')*inverse<B('4.6')
assert B('.53')*B('1.03')/B(J).sqrt()<B('.012')
assert B('.53')*B('4.6')/(B(J).sqrt()*J)<B('.000021')
assert B('.05')*(r/D)**63/(1-r/D)*(B('.23')/U)**139<B('1e-90')
assert B('.05')*(r/D)**63/(1-r/D)*(B('.04')/U)**139<B('1e-160')
assert B('.05')/(1-r/D)*(B('1.1')/(U*B(M).sqrt()))**140<B('1e-66')/M
assert B('1.05')*B('.009')<U
# Simple derivative and frame estimates.
assert 3*(108*B('.05')+256*B('1.24'))+45*12*B('.012')<980
assert 3*108*B('.00005')+45*12*B('.000021')+B('.01')<B('.04')
assert 6+5100*B('.0094')<54
def W(j,L,R):return 10**9*j*(B('1.02')/(B(R)*B(j).sqrt()))**(L+1)
def H(j):return B('1e-90')*(B(J)/j)**9*(-6500*r*(j-J)).exp()
assert W(J,269,'.20')<B('1e-252')
assert W(M,641,'.009')<B('1e-305')
assert M*B('1e6')*(B('5.1')/B(M).sqrt())**140<H(M)/100
assert J*B('1e6')*(B('5.1')/B(J).sqrt())**140<H(J)/100
# Logarithm of j b_j/H(j) is convex.
s=B('1.02')/B(M).sqrt()
mismatch=(s/B('.23'))**140+B('.05')/(1-r/D)*((s/U)**270+(r/D)**63)
assert mismatch<B('1e-147') and H(M)>B('1e-128')
assert (B('1.02')/(B('.23')*B(J).sqrt()))**140<B('1e-140')
print('PASS moving and fixed radius, far mismatch',mismatch.str(7),'allowance',H(M).str(7))
print('PASS starting radii',W(J,269,'.20').str(6),W(M,641,'.009').str(6))
w=(2*B.pi()**2)**228/factorial(227)
r0=r/a
assert r0**63<B('1e-113')
assert B('1e-50')*w/r**228/4503063780+40 <B('2e1445')
print('PASS physical stationary scale, upper for S225 below 2e1445 under the chain hypotheses')

# Operator norm of the signed 229th coefficient and the two scale comparisons.
b=B('4503063780.5','0.5')
epsilon=2*b*r**228/w
assert B('1.56136e-1495')<epsilon<B('1.56138e-1495')
assert B('1.00586e-1083')<2*b*a**228/w<B('1.00587e-1083')
assert B('2.68931e152')<2*b/w<B('2.68932e152')
print('PASS exact functional, unit position allowance at 2^-24',epsilon.str(10))

from fractions import Fraction as Q
from itertools import product
def dot(u,v):
    assert len(u)==len(v)
    return sum(x*y for x,y in zip(u,v))
def act(A,x):return tuple(dot(row,x) for row in A)
def dual(L,A):return act(tuple(zip(*A)),L)
def positive(x):return tuple(abs(i) for i in x)
def absact(A,x):return tuple(dot(positive(row),x) for row in A)
def direction(L,P,F,d,R,v):
    """Vetted inputs: P nonsingular, R bounds |I-P F'| throughout box."""
    n=len(v)
    assert n>0 and all(len(row)==n for row in [L,P,F,d,R,*P,*R])
    assert all(isinstance(x,(int,Q)) for row in [L,F,d,v,*P,*R] for x in row)
    assert all(x>=0 for row in [d,*R] for x in row) and all(x>0 for x in v)
    a=act(R,v)
    for i,j,k,u in zip(act(P,F),absact(P,d),a,v):
        if not (abs(i)+j+k<=u and k<u):raise ValueError('no inclusion')
    g=dual(L,P)
    return -dot(g,F),dot(positive(g),d)+dot(positive(L),a)
if __name__=='__main__':
    # Two adjacent physical row weights, omitting their common scale.
    L=(Q(1,2),1)
    H=10**200
    P=((2*H,0),(1-H,1))
    d=(1,1)
    T=act(P,d)
    v=(3*H,2*H)
    F=(0,0)
    R=((0,0),(0,0))
    c,h=direction(L,P,F,d,R,v)
    assert c==0 and h==2 and dot(L,absact(P,d))==2*H
    assert max(abs(dot(L,act(P,e))) for e in product((-1,1),repeat=2))==h
    # Independent nonlinear scalar test, with residual at the center.
    # F(t) = -1/8+t+t^2, v=1/4, P=1. Its positive root lies in the box.
    t=direction((1,),((1,),),(-Q(1,8),),(0,),((Q(1,2),),),(Q(1,4),))
    assert t==(Q(1,8),Q(1,8))
    for bad in [Q(51,100),1]:
        try:direction((1,),((1,),),(-Q(1,8),),(0,),((bad,),),(Q(1,4),))
        except ValueError:pass
        else:raise AssertionError
    print('PASS exact directional tests, 10^200 ratio in a synthetic linear example')
    print('PASS nonlinear inclusion with a closed self-map and rejected larger defects')
