"""Exact checks for the local contact residual certificate."""
from fractions import Fraction as Q
from math import isqrt
if not __debug__:
    raise RuntimeError('Enable Python assertions')
L=Q(9,4)
s=1/L
c=L-1
a=Q('.24')
b=Q('.26')
q=Q('.98')
assert a-a*a/2>(1-s)**2/2
assert q*(1-b)*(1-L*b)>(L*(1-a)-1)*(1-(s+1-b)/2)
assert b*b/(2-b-s)<Q('.053')
assert q*(1-b-Q('.053')/2)*(1-L*Q('.313'))/(1-a-Q('.313'))>b*c/(1-b)
print('PASS all terminal barrier margins')

# Exercise endpoint cases and nonzero shifts at widely separated scales.
# For constant unit curvature the tilted trial is an exact quadratic.
def sqrt_bounds(v):
    D=10**55
    u=isqrt((v*D*D).__floor__())
    assert u*u<=v*D*D<(u+1)**2
    return Q(u,D),Q(u+1,D)
def left(t):
    return t-t*t/2
count=0
missing=[0,0]
for i in range(7):
    for j in range(7):
        x=a+Q(i,300)
        y=1-b+Q(j,300)
        target=left(x)+Q(1,2)-left(y)
        for step in (-70,-30,-12,-6,-5,-4,-3,-2,-1,0,1,5,20):
            for sign in (-1,1):
                w=sign*Q(2)**step
                # Twice the polynomial Y+w(1-Lt) equals t^2 - B t + C.
                B=x+y+2*L*w
                C=x*y+2*w
                lo,hi=sqrt_bounds(B**2-4*C)
                assert (B-lo)/2 < s < (B+lo)/2
                l0=max(0,(B-hi)/2)
                l1=max(0,(B-lo)/2)
                r0=min(1,(B+lo)/2)
                r1=min(1,(B+hi)/2)
                assert 0<=l0<=l1<s<r0<=r1<=1
                missing[0]+=int(l1==0)
                missing[1]+=int(r0==1)
                if sign>0:
                    assert left(l0)+Q(1,2)-left(r1)>target
                else:
                    assert left(l1)+Q(1,2)-left(r0)<target
                count+=1
assert min(missing)>0 and count==1274
print('PASS',count,'rational tilt tests, missing arcs',*missing)

# Polynomial identity for the quantile lower bound after scaling to unit mass.
def pair_integral(a):
    b=a+Q(1,2)
    def I(t):
        return t**3/3-(a+b)*t*t/2+a*b*t
    return I(Q(1))+2*(I(a)-I(b))
# Equality of cubics follows from four distinct inputs.
for x in (Q(0),Q(1,10),Q(1,4),Q(1,2)):
    assert pair_integral(x)==Q(1,16)+(x-Q(1,4))**2
assert pair_integral(Q(1,4))==Q(1,16)
print('PASS sharp cubic disagreement integral')

