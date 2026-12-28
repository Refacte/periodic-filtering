"""Exact rational checks on the onset margins. No tower is instantiated."""
from fractions import Fraction as F
def check(v):
    if not v: raise ArithmeticError("test failed")
two=F(2)
c,p,r,alpha,nu,d=[two**(-i) for i in (12,24,18,54,90,160)]
b0=c/2
A=20
gap=4503000000
check(F('4503064022.2138559861')-F('1e-10')-242>gap)
check(100**2*alpha/p<F(1,100))
check(40**2*alpha<F(1,100) and 4*c<F(1,100))
check(c/4-A*p>c/8 and 19*p/2>two**(-22))
check(r*alpha/2>two**(-78)>two**(-82)>nu)
check(2*A*d < min(nu/2,nu*r/6,c/2-A*p))
check(r<b0 and 1/b0==8192)
print('PASS graph disks, side errors, middle rates, slit radii and gap')
delta=d*d/8
e=2*delta
R=1+delta
check((R*R+1-d*d)/2 <= 1-e)
check((1-e)/R + 4*e/10000+e/100 < (1-e/2)/R-e/4)
check(3*3*e/8>e and 3*(e/8*(1-e/100)-F(11,10)*e/1000)>e/4)
check((1+delta)*2*F(22,7)/(1-e/2)<7)
check(F(1,2)*two**(-72)*e/(16*24)>two**(-450))
check(12*two**35*two**((450+322+14)*3//2)<two**1500)
print('PASS compact arcs, projection and exponential quotient margins')
# Lower substitution M >= 2^1024. Divide through by the largest powers first.
M=two**1024
check(two**340*delta/4==two**15>202)
check(8192*A*4 < two**340*M**60)
check(32/M**55 + 64/(delta**2*M**100)<two**340*gap)
check(20*two**110*(1+8192+2*(two**91+8192*two**182))<M)
print('PASS normalized derivative constants, weighted slit and outer arc budgets')
# The accidentally tempting small early-integral simplification is false.
check(6*19*d*M**100>1)
# A direct unweighted exponential error on the middle line may be too big.
check(19*p/2>nu and c/4>20*p)
# Logarithm / subtraction signs through the first twelve terms, finite differences.
from math import comb, factorial
for k in range(2,202):
    for j in range(min(12,k)):
        val=sum(F((-1)**(l+1)*comb(j,l),k-l) for l in range(j+1))
        check(val==F((-1)**(j+1)*factorial(j)*factorial(k-j-1),factorial(k)))
    for n in (k,k+1):
        K,L=241,4503064022
        check((-1)**(n+1)*(K-(-1)**n*L)>gap)
        check((-1)**(n+1)*(K+(-1)**n*L)<0)
print('PASS rejection tests, parity and higher-log transfer at 200 orders')
