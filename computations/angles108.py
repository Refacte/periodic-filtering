from fractions import Fraction as F
from math import factorial
def upper(x):
    c=2*x*x-1
    a,b=F(1),c
    s=F(1)
    for j in range(1,15):
        s+=2*F(-1,2)**j*b/(2*j+1)
        a,b=b,2*c*b-a
    return s+F(2,31*2**14)
for i in range(18):
    x,y=F(i,20),F(i+1,20)
    s=F(-4713,1000)*y
    u=sum(s**j/factorial(j) for j in range(26))
    assert u>0
    d=u*u+2*u*min(3*x*x/2,F(3,10))
    assert F(116,1000)*upper(x)-d/(2+2*d) < F(109,1000)
assert upper(F(9,10))<F(4,5)
assert sum(F(4239,1000)**j/factorial(j) for j in range(21))>68
print("PASS")
