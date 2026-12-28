"""Finite rational checks for the complete norm and the order-ten contour test.
No estimates of the unknown outer arc or physical jump are inputs to this file.
"""
from norm115 import Q, R, p, q, b0, b1, H, M, K1, h, falling, V
from math import factorial
if not __debug__: raise SystemExit('Enable assertions')

# For the effective tail of the test with the original 34-term comparison.
# Multiply by m+1=k. On either parity all terms with j>=1 decrease.
for n in (236,237):
    m=n-2
    assert (m+1)*(H(n)[1]+sum(
        2**j*q**(2*j-1)*h(n,j)/b0/falling(m,j) for j in range(1,34)))*b1<10**15
assert Q(236,235)*2*q*q/(235*R)<1
print('PASS 34-term correction after multiplying by k is below 1e15 from n=236')

# h ratios to the exact decimals verified in multi115 for j<=10.
def F(n,J,pi):
    return sum(2**j*pi**(2*j-1)*h(n,j)/falling(n-2,j) for j in range(1,J))
def bounds(n):
    g0,g1=H(n)
    eps=Q(1,10**7)
    return (b0+(1-eps)*F(n,11,p)-b1*g1,
            b1+2*K1+(1+eps)*F(n,11,q)-b0*g0)
for n,x,y in ((229,-46050,-46048),(230,67222,67224),
              (231,113660,113663),(233,137570,137574)):
    lo,hi=bounds(n)
    assert x*10**6 < lo < hi < y*10**6
    print('PASS scaled 11-term comparison, millions',n,x,y)
for n in range(230,240):
    assert bounds(n)[0]>b1
assert 238*H(240)[1]<1 and 2*q*q*239/(R*239*238)<1
assert 2*p*p*h(230,1)*(1-Q(1,10**7))>q*b1
assert 2*p*p*h(231,1)*(1-Q(1,10**7))>q*b1
assert 2*q*q/(R*217)<1
print('PASS lower floor b and increasing margins after falling-factorial scaling')
scale=falling(227,11)
beta=Q(factorial(10),scale)
assert scale==64475982254268405684864000 and 11*b0>46*10**9
for t,u,v in ((Q('1.10'),5*10**19,4*10**29),(Q('1.25'),2*10**32,4*10**29)):
    assert t>Q(227,216)
    assert u/t**227+beta*v < 43*10**9
    print('PASS sufficient contour budgets at',t,'total < 43 billion')
# Model-only checks of feasibility. Terms j=11,...,33 are fixed decimals.
# For the two cut contributions use the sum of the absolute values.
from norm115 import rows
def model(j):
    return 2**j*q**(2*j-1)*sum(map(abs,rows[j]))/falling(227,j)
assert sum(model(j) for j in range(11,34))<Q('9.761')*10**9
# Full beta moment bounds a truncated-cut integral with monotone constant extension.
assert q**2*2/(217*R)<1
geo=b1*H(229)[1]
assert geo<203*10**9
assert Q('9.761')*10**9+Q('.17')*geo+Q('1.7')*10**9<46*10**9
print('PASS exact model omitted terms < 9.761 billion, geometric sensitivity 17% plus 1.7 billion')
print('Physical error and contour inputs remain unknown.')

assert -bounds(229)[1]>Q('10.22')*b1
for n in range(230,240):
    assert bounds(n)[0]*falling(n-2,2)>Q('10.22')*b1*falling(227,2)
for n in [230,231]:
    for j,x in enumerate([0,577,206000,56000000,13000000000]):
        if j:
            assert (1-Q(1,10**7))*2**j*p**(2*j-1)*h(n,j)>x*b1
assert 790000>Q('10.22')*falling(227,2)
print('PASS exact eleven-term margin for the interior grid criterion')
