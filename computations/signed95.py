'''Exact upper bound for the limiting interpolation perturbation.'''
from fractions import Fraction as F
from math import prod
def check(x):
    if not x:raise ArithmeticError
m=F(55,100)
def lower(j):
    return 1+(F(54,100)**j if j%2 else -m**j)
def P(k):
    return prod(lower(i) for i in range(1,k+1))
# P_k >= 1-sum m^(2i), and every individual factor >= 1-m^2.
p=1-m**2/(1-m**2)
C=1/((1-m**2)*p**2)**2
check(C<21)
def term(a,l):
    return m**(a*(a+2)+l)/(lower(l+a)*P(l-1)*P(a))**2
s=sum(term(a,l) for a in range(7) for l in range(1,21))
tail=C*(m**21/(1-m)**2 + m**63*m/(1-m)**2)
check(s<F(87,100) and tail<F(1,100))
print('PASS first 140 terms < 0.87, omitted sum < 0.01, limiting perturbation < 0.88')
