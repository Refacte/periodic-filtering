"""Four four-cell records. Exact rational certificate, no numerical solver or imports beyond stdlib.
Sign and normalization derivation in FixedMass.md.
"""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
if not __debug__: raise RuntimeError("Enable assertions")

def root(x):
    M=10**30
    n=isqrt(x.numerator*M*M//x.denominator)
    a,b=Q(n,M),Q(n+1,M)
    assert 0<=a and a*a<=x<b*b
    return a,b

@lru_cache(None)
def em(x): # bracket exp(-x) by Taylor polynomials of odd and even degrees
    assert 0<=x<=64
    # Taylor remainders have alternating signs at every x>=0.
    v=r=Q(1)
    for j in range(1,261):
        v *= -x/j
        r += v
    return r-v,r

def check(slow,fast,A,d,D,b,x1,x2,x3,goal):
    slow,fast,A,d,D,b,x1,x2,x3,goal=map(Q,(slow,fast,A,d,D,b,x1,x2,x3,goal))
    if slow in (Q("0.0000004"),Q("0.00005")): assert 1/slow==A/fast
    assert 0<slow<fast<=16 and 0<A and 0<=D<d<1 and 0<b<1
    a,B=root(1+2*d-b*b)
    r=root(1-(1-a)**2+d)[0],root(1-(1-B)**2+d)[1]
    q,Q1=root(1-(1-b)**2+d)
    switches=[r,(1+a,1+B),(3-b,3-b),(4-Q1,4-q)]
    assert 0<a<=B<1
    for i,(l,h) in enumerate(switches):
        assert i<l<=h<i+1
    # Rational heights; the middle one is deliberately lowered.
    x=[0,x1,x2-(d-D)/12,x3,0]
    assert x[1]>0 and x[2]<0 and x[3]>0
    # G'' = exp(-slow*t)+A*exp(-fast*t)
    def G(t):
        return tuple(i/slow**2+A*j/fast**2 for i,j in zip(em(slow*t),em(fast*t)))
    def K(i,t):
        assert i<=t<=i+1
        v=t-i
        return tuple((1-v)*(x[i]-G(i)[1-j])+v*(x[i+1]-G(i+1)[1-j])+G(t)[j] for j in [0,1])
    # beta_2 = K'(2-) - K'(2+), strict lower bound on -beta_2.
    m=2*(G(2)[0]-x[2])-(G(1)[1]-x[1])-(G(3)[1]-x[3])
    assert m>0
    total=Q(0)
    for i,(l,h) in enumerate(switches):
        # The prescribed initial sign is negative, positive, negative, positive.
        diff=d-D
        width=[Q('1e-12'),diff*Q('0.23'),diff*Q('0.07'),Q('1e-12')][i]
        L,H=l-width,h+width
        assert i<L<=l<=h<=H<i+1
        left,right=K(i,L),K(i,H)
        if i%2==0:
            assert left[1]<0<right[0]
        else:
            assert left[0]>0>right[1]
        # On the disagreement segment K is monotone by convexity
        # and the indicated more-negative value on the proper side.
        j=[Q(1,2),Q(2),Q(2),Q(7,2)][i]
        assert (j<L if i%2==0 else H<j)
        assert K(i,j)[1]<min(left[0],right[0])
        # The unknown true zero is in (L,H), the sign witness switch in [l,h].
        M=max(abs(t) for t in K(i,l)+K(i,h))
        total+=2*(width+h-l)*M
    mass=1/slow+A/fast
    gap=(m*(d-D)-total)/mass
    print('main normalized %.7g, loss %.7g, gap %.7g'%(m*(d-D)/mass,total/mass,gap))
    assert gap>goal
    print('PASS C_%s-C_%s > %s for rates %s, %s and amplitude ratio %s'%(d,D,goal,slow,fast,A))

check('0.001',16,52184237,'0.00161','0.0016','0.28645657272588626',
      '0.8436917912592444','-0.01432026160298815','0.14860945833461395','3e-18')
check('0.01',10,'290669.5654','0.001',0,'0.28547514308297295',
      '0.9390211712006361','-0.014178150204806367','0.14478116656120915','3e-12')
check('0.0000004',16,40000000,'0.0016104160210852296','0.0016','0.28657819551383151',
      '0.83979954397542378','-0.014362488753679438','0.14905829560988343','2e-18')
check('0.00005',10,200000,'0.00078337919276199968','0','0.28672962644809086',
      '0.91207467242267204','-0.014683187006445343','0.14925057387021556','1e-12')
