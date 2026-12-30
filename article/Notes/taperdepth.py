"""Exact arithmetic checks for TaperDepth.md."""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

d=Q(1,625)
r=Q(1,25)
assert r*r==d
b=Q('0.28565')
u=Q('0.297075')
t=Q('0.2991')
assert b*b<2*r+d and u < b*(1+r)
assert (1-b)**2-d < 2*t-t*t
eps=Q('0.0024')
assert 0<u<t<Q('.3')
assert (t-u)*(1-u)/(2*u)<eps
def moment(m):
    return Q(1,(m+1)*(m+2))
def tail(m):
    a=Q('.3')
    return moment(m)-a**(m+1)/(m+1)+a**(m+2)/(m+2)
assert eps/tail(4)<Q('.073')
assert tail(1)>Q('.12') and eps/tail(1)<Q('.02')
loss=Q('.153')
assert sum(comb(4,m)*moment(m) for m in range(5))==Q(19,10)
assert Q('.073')*Q(19,10)<loss
assert sum(z*moment(j+4) for j,z in enumerate([35,-84,70,-20]))==Q(5,36)
assert Q(5,36)+Q('.02')*Q(2,3)<loss
e=Q('.008')
assert 2*eps/(Q('.927')*(1-t))<e
assert Q(1,2)-Q(1,16)-Q('.3')**2-2*e>Q('.33')
l,h=Q('.04'),Q('.16')
def upper(x):return eps+x/4-x*(1-x)/2+loss*x
assert upper(l)<0 and upper(h)<0
assert Q(1,2)-2*(h-l)+h*h-l*l==Q('.284')
assert Q('.284')<Q('.33')
print('PASS rational checks for tapered and interior clipping constant',d)
