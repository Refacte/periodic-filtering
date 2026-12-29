"""Rational constants for the local critical row and the signed energy test."""
from fractions import Fraction as Q
assert __debug__
J=2450
n=2482
def eta(i):return Q('3e-17')*Q(36,i)**20
def win(i):
    # Binary search for the first passing integer.
    lo=-1;hi=i-J
    while hi>lo+1:
        mid=(lo+hi)//2
        if Q('.016')*Q('.024')**mid<=eta(i):hi=mid
        else:lo=mid
        if hi>10**7:
            # For the diagnostic with a very large site, avoid huge exponents.
            raise ValueError('test a smaller site here')
    return hi
assert Q('.016')*Q('.024')**32<eta(n)
ratio=Q(J+1,J)**20
assert ratio<Q('1.009') and ratio*Q('.024')<1
s0=Q('.0205')
assert Q('.164')*s0<Q('.0035')
assert Q('1.5')>Q('1.22')*s0
den=Q('.99994')
assert 1-Q('.016')*Q('.0035')>den
assert (Q('.722')/J+Q('.016')*Q('.023'))/den<Q('.00067')
assert (Q('.023')+Q('.016')*Q('.0035'))/den<Q('.024')
assert Q('1.016')/den<2
assert ratio*(Q('.024')*70+62)<70
print('PASS cone, ratio contraction, transfer perturbation and moving window')
for j in (n,2500,4200,10000,50000):
    w=win(j)
    assert 0<w<=j-J
    e=Q('.016')
    for i in range(j-w,j):e=Q('.024')*e+62*eta(i)
    assert e<71*eta(j)
    assert Q('.016')*Q('.024')**(w-1)>eta(j)
    print('site',j,'window',w)
assert Q('.60')/Q('.27')<Q('2.23')
assert 2*(1-Q('1.89')/J)>1
assert 49**2<n
assert Q('6.096')+6*71*Q('2.23')/(49*n)<8
assert 8*Q('.7')*n**2*eta(n)<Q('.01')
assert Q('.7')/Q('.99')<Q('.71')
assert Q('.7')*Q('.71')*8*Q('1.016')+Q('.7')*71/(49*n)<5
total=5*n**3*eta(n)*(1+Q(n,16))
assert total<Q('6.1e-41')
assert (Q('.7')+Q('6.1e-41')*10**38)**2<Q(4095,8192)
print('PASS signed row approximation, sum below 6.1e-41 and energy with 1e38 allowance')
# Alternative semi-local test using tangent-compensated tails and exact ratios.
j=2454
assert Q('2e-45')*(1+Q(2*j,33))<Q('3e-43')
assert (Q('.7')+Q('3e-43')*2*10**40)**2<Q(4095,8192)
print('PASS first-tail energy with 2e40 allowance on individual normalized sites')
