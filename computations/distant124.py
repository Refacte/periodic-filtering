"""Small rational inequalities for Sections 700-704.
These verify scalars in the proof. They do not perform a contour estimate.
"""
from fractions import Fraction as Q
from math import factorial
if not __debug__:raise ValueError
B=2**1024 # lower bound only, never substitute this for the physical constants
assert 1000*4>300 and 1000>2*30 and 1000>30*20
assert 40*30>1000
assert 1+Q(1,52)<Q(103,100) and (1+Q(1,52))**3<Q('1.04')**2
assert Q(1,26)<Q('.2')**2
# central sum using both tails of the power majorant in the real abscissa
assert 4*Q('1e-25')*26*6*Q(25,26)**30*(106+4*26/Q('27.5'))<Q('1e-20')
assert (8*Q('1e-20')+Q('.26e-19'))/(1-Q('.26')) < Q('1.44e-19')
assert 3+Q('.02')*4<4 and Q(1,6)+Q('.02')<Q(1,4)
assert 40**2*Q(1,2**54)<Q(1,100)
print('PASS critical step, weighted sums and stationary budgets')
# x>=M^3, H<M, log(1+x)<=2sqrt(x). Use pi<4.
assert 100*4*101+100+40<2**16 and 2**116<B
assert 2*Q(1,2**12)<Q(1,8)
assert 2**54*2<B
# n>=M^4, graph index>M^3, j/2 easily pays nu*n.
assert Q(1,2**56)-Q(1,2**99)>Q(1,2**90)
print('PASS early analytic seed and absorption exponents')
a=20
delta=Q(1,2**235)
nu=Q(1,2**90)
assert 2**13*a*(delta+Q(1,B**5))<nu/2
assert Q(2**13*a,B)<Q(1,2)
assert 2**245*delta/4==256
assert Q(2**245-2)*delta/4>255
assert 2**13*a*4<B and 2**245*B > 32+2**476
assert 20*3**70*(1+Q(8,nu*B**4))<B
print('PASS logarithmic neighborhoods, outer price and slit integral scales')
assert B>4*factorial(13)*4**14+2
assert 2*factorial(12)<B
assert 2**237*14<B
assert 13<B
assert B**72<(2**245*B**45)**2
# Geometric correction, after multiplication by phi. At l>=1024 use
# A/R<100, l! >= (l/3)^l and R^(-1) < 5.
assert 500*1024**13<2**1024 and Q(1025,1024)**13<2
print('PASS normalized remainder, reciprocal cancellation and factorial comparison')
