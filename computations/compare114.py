"""Exact test of a fixed two-term model plus the 34 saved harmonic amplitudes.
No claims on physical agreement with that model. All inputs are exact rationals here.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
p,q=Q('3.14159265358979323846264338327950288'),Q('3.14159265358979323846264338327950289')
R,C=Q('.202895118378028313'),Q('.0485')
d=[(Q(a[2]),Q(a[3])) for line in Path('diag114-34.txt').read_text().splitlines()
   if (a:=line.split()) and a[0]=='amplitudes']
assert len(d)==34
def weight(n,j):
    l,r=d[j]
    return -(-1)**j*l-(-1)**n*r
def ratio2(n,pi):
    value=sum(weight(n,j)*factorial(n-2-j)/(2*pi*pi)**(n-1-j)
        for j in range(len(d)))/pi
    return (value*R**n/C)**2*n**3
for j in range(len(d)):
    for n in (230,231):
        assert weight(n,j)>0
        assert (229-j)*R*weight(n+1,j)>4*q*q*weight(n,j)
for n,l,u in [(229,'0.820','0.821'),(230,'1.891','1.893'),(233,'23.84','23.86'),(234,'56.01','56.03')]:
    assert Q(l)**2<ratio2(n,q)<ratio2(n,p)<Q(u)**2
    print('PASS fixed model',n,l,u)
assert Q('.821')*109<91 and Q('1.891')*7>13
assert Q('1.891')*2*45>155
assert Q('1.891')*4*25>175
assert Q('23.84')>19
print('PASS model tests for a conditional onset at 230 and a one-order falsification test at 233')

# k times the normalized factorial model coefficient. No evaluation of the orbit here.
def scale(n,pi):
    return sum(weight(n,j)*(2*pi*pi)**j*factorial(n-2-j)/
        (pi*factorial(n-2)) for j in range(len(d)))
assert all(weight(n,0)/q>4503000000 for n in (235,236))
assert all(scale(n,p)>145000000000 for n in range(229,236))
assert scale(233,p)>151000000000
assert 145000000000*(1/Q('.821')-1)>30*10**9
assert 145000000000*(1-1/Q('1.891'))>60*10**9
assert 151000000000*(1-1/Q('23.84'))>144*10**9
assert 4503000000*(1-1/(Q('1.891')*64))>4460000000
print('PASS normalized margins for the boundary norm tests')
