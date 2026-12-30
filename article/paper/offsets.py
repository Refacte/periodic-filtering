"""Rational brackets for the universal offset transitions in Theorem 4.

Python 3.10+, standard library, assertions enabled. No input data.
"""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

N = 32
TARGET = F(3,16)

def tail(z):
    # Consecutive terms past N+1 have ratios at most z/(N+2).
    assert 0 <= z < N + 2
    return z**(N+1)/factorial(N+1)/(1-z/(N+2))

def exp(x):
    q = sum(x**i/factorial(i) for i in range(N+1))
    return q, q + tail(x)

def triangle(n, r):
    if n == 1:
        return F(1, r+2)
    return F(2**(r+2)-2, (r+1)*(r+2))

def moment(n, r):
    return sum(comb(4,q)*F(-1,n)**q*triangle(n,r+q) for q in range(5))

def left(n, x):
    assert n >= 1 and x >= 0
    z = min(n,2)*x
    q = sum(moment(n,i)*x**i/factorial(i) for i in range(N+1))
    return q, q + tail(z)*moment(n,0)

def right(x):
    assert x > 0
    lo, hi = exp(x)
    return ((1-1/lo)/x)**2, ((1-1/hi)/x)**2

def enclose(u, v, digits=26):
    scale = 10**digits
    lo, hi = (u*scale).__floor__(), (v*scale).__ceil__()
    return f"[{lo},{hi}] 10^-{digits}"

assert [moment(i,0) for i in [1,2,3]] == [F(1,30), F(31,240), F(301,1215)]
assert left(1,F(2))[1] < TARGET
assert left(2,F(0))[1] < TARGET < left(2,F(1))[0]
assert left(3,F(0))[0] > TARGET
assert right(F(1))[0] > TARGET > right(F(2))[1]

def isolate(f, increasing):
    low, high = 0, 2 * 10**15
    while high - low > 1:
        mid = (low + high)//2
        x = F(mid,10**15)
        u, v = f(x)
        assert u > TARGET or v < TARGET
        if (v < TARGET) == increasing:
            low = mid
        else:
            high = mid
    def fmt(i):
        return f"{i//10**15}.{i%10**15:015d}"
    print(fmt(low), "< rate <", fmt(high))
    for i in [low,high]:
        u,v = f(F(i,10**15))
        print("  value",fmt(i),enclose(u,v))

print('L_1(2)',enclose(*left(1,F(2))))
print('L_2(1)',enclose(*left(2,F(1))))
print('L_2 transition')
isolate(lambda x:left(2,x), True)
print('Right transition')
isolate(right, False)
print('PASS exact moments and brackets for both rate thresholds')

# Check finite k independently by integrating powers of y=2-x.
# H_k(y)=(2-y)^4 Q((2-y)/k) / [16 Q(2/k)].
from functools import cache

def Q(z):
    return 35-84*z+70*z*z-20*z**3

@cache
def coeff(k,r):
    assert k>=2
    return sum(c*F(1,k)**i * sum(comb(4+i,t)*2**(4+i-t)*(-1)**t*
        triangle(2,t+r) for t in range(5+i)) for i,c in enumerate([35,-84,70,-20]))

def fixed(k,x):
    assert k>=2 and x>=0
    d=16*Q(F(2,k))
    assert d>0
    lo=sum(coeff(k,i)*x**i/factorial(i) for i in range(N+1))/d
    return lo,lo+tail(2*x)*coeff(k,0)/d

assert 1-TARGET>0  # At k=1 the left half with x≥1 alone gives at least 1/2.
assert F(1,2)>TARGET
for k in range(2,5):
    assert fixed(k,F(0))[0]>TARGET
for k in range(5,8):
    assert fixed(k,F(1,64))[1]<TARGET<fixed(k,F(1,4))[0]
    print('k =',k)
    isolate(lambda x:fixed(k,x),True)
assert fixed(8,F(1,4))[1]<TARGET
assert F(4,3)*F(5,36)<TARGET
print('k = 7, rate 1/4',enclose(*fixed(7,F(1,4))))
print('k = 8, rate 1/4',enclose(*fixed(8,F(1,4))))
# Positive coefficients of 3 Q(2z) minus the left-hat upper polynomial.
def gap(y):
    z=F(1,8)-y
    av=sum(c*z**i*(triangle(2,i+4)*F(7,4)-triangle(2,i+5)/2+
        triangle(2,i+6)/16) for i,c in enumerate([35,-84,70,-20]))
    return 3*Q(2*z)-av
for y in [F(0),F(1,16),F(1,8),F(1,4)]:
    assert gap(y)==F(2663,3072)+F(127609,1152)*y+F(52087,144)*y*y+F(5803,18)*y**3

# Reserve and localization, with no hidden scale factor.
m=2**17
alpha=F(1,m)
c,C=F(1,256),257
L=19660800*512**2
M=3072/alpha**4+1680*(m+1)**5
A=32*(3352*L+M+F(3,32)*(560+24/alpha**4))
U=2+4*A+6*C*(5*(136+(4*A+1)/c)+2*A)
assert U==16426902868879469541382521330826864370
assert U>24*27300000**4
assert 6*C/(c+6*C)==1-F(1,394753)
assert 512*(alpha+1/F(m))**2<=1/F(m)
assert 40*F(1,16384)<=F(1,256)
print('L, M, A, U',L,M,A,U)
print('PASS finite offset classification, gap polynomial and uniformity arithmetic')

