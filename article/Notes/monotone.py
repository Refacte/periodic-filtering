"""Exact checks for Monotone.md, including a two-pole separation certificate.
Only integers and fractions. No numerical solution of an LP.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

def root(A):
    """Outward nonnegative square root on a fixed decimal mesh."""
    M=10**95
    n=isqrt((A.numerator*M*M)//A.denominator)
    l,h=F(n,M),F(n+1,M)
    assert 0<=l and l*l<=A<h*h
    return l,h

def threshold(d):
    l,h=root(d)
    # Sign of 4(2+u)^2(2u+u²)−((1+u)^4−u²)^2
    v=lambda u:4*(2+u)**2*(2*u+u*u)
    w=lambda u:(1+4*u+5*u**2+4*u**3+u**4)**2
    assert v(h)<w(l) or v(l)>w(h)
    return v(l)>w(h)

def sign(d,b):
    # G = H - J sqrt(A) on 0 < b < 1/2
    A=1+2*d-b*b
    H=6*b-(5+A)*b*b-1+d
    J=2*b-4*b*b
    assert A>0 and J>0 and (H<=0 or H*H!=J*J*A)
    return H>0 and H*H>J*J*A

def family(D,d):
    assert 0<=D<d<F(17,10000) and not threshold(d)
    assert d>=F(16,10000)
    # Locate the unique crossing by exact signs, then enclose parameters.
    b,B=F(28,100),F(3,10)
    assert not sign(d,b) and sign(d,B)
    for _ in range(220):
        m=(b+B)/2
        if sign(d,m):B=m
        else:b=m
    assert not sign(d,b) and sign(d,B)
    a=root(1+2*d-B*B)[0]
    A=root(1+2*d-b*b)[1]
    assert F(95,100)<a<A<1-root(d)[1]
    q,Q=b*(2-A),B*(2-a)
    assert 0<q<Q<1
    t,T=1-root(1-(1-A)**2+d)[1],1-root(1-(1-a)**2+d)[0]
    assert 0<t<T<F(1,32)
    c,C=a*(2-B)/2,A*(2-b)/2
    assert F(1,2)<c<C<1
    # Confirm nodal constraints independently by half-hat sign areas.
    assert 2*t-t*t-(1-a)**2 < -d < 2*T-T*T-(1-A)**2
    assert a*a+b*b-1 < 2*d < A*A+B*B-1
    assert 2*q-q*q-(1-b)**2 < -d < 2*Q-Q*Q-(1-B)**2
    # Check taps at left join, right join, and outer endpoints.
    k,K=c/T,C/t
    v,V=(k-F(1,2))/(1+T),(K-F(1,2))/(1+t)
    assert 0<v<V
    assert (1-T)*(k+v)>0
    assert k-T*V+(2+a-B)/2>0
    assert (2-A+b)/2+(1+q)/2>0
    assert (1-Q)/2>0
    # Quantify the two-pole approximation without forming an enormous e^L.
    # exp(L(1-delta)) >= 1+L(1-delta) > 2/delta,
    # exp(L) >= L^6/720, hence the denominator in the formula for T
    # exceeds delta*L^4/1440−1/2. Its numerator lies in (0,1).
    L=10**60
    eps=F(1,L)
    assert 1+L*(1-T)>2/t
    lb=t*L**4/1440-F(1,2)
    assert lb>1
    sup=4*eps+1/lb
    gamma=(2-A-B)*(d-D)**2/32
    err=4*(D+d+F(1,4))*sup
    assert 0<err<gamma
    return gamma-err

M=10**21
low,high=F(1620292149266512762,M),F(1620292149266512763,M)
assert not threshold(low) and threshold(high)
assert not threshold(F(16,10000)) and threshold(F(17,10000))
print("PASS 0.001620292149266512762 < d_* < 0.001620292149266512763")
assert family(F(0),F(16,10000))>0
for j in range(1,33):
    d=F(16,10000)+F(j,32)*(low-F(16,10000))
    assert family(d-F(1,M),d)>0
# A counterexample to clipping at the lower endpoint of the bracket itself.
d=low+F(1,10**22)
assert not threshold(d)
assert family(low,d)>F(1,10**48)
print("PASS 34 exact monotone examples, signed half-hats, arc positions and jumps")
print("PASS normalized two-pole separation at D = 0.001620292149266512762")
print("Uniform positive gap lower bound for the final example before normalization > 10^-48")

