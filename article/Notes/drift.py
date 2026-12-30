"""Rational checks for the finite-window thresholds in Drift.md.
Use Python 3.10+ with assertions enabled. No other files required.
"""
from fractions import Fraction as F
from math import factorial, comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

N = 32
target = F(3,16)
scale = 10**15

def triangle(n, r):
    if n == 1:
        return F(1,r+2)
    return F(2**(r+2)-2,(r+1)*(r+2))

def moments(k, n):
    assert k >= n and n in (1,2)
    c = [F(a,k**i) for i,a in enumerate((0,0,0,0,35,-84,70,-20))]
    b = [sum(c[j]*(-1)**i*comb(j,i)*n**(j-i) for j in range(i,8))
         for i in range(8)]
    assert b[0] > 0
    return [sum(x*triangle(n,r+i) for i,x in enumerate(b))/b[0] for r in range(N+1)]

def compare(m, n, l):
    assert 0 <= l <= 2
    x = l*n
    tail = x**(N+1)/factorial(N+1)/(1-x/(N+2))
    low = sum(u*l**i/factorial(i) for i,u in enumerate(m))
    high = low + m[0]*tail
    assert low > target or high < target
    return low > target

def root(k, n):
    m = moments(k,n)
    a, b = 0, scale
    assert not compare(m,n,F(a,scale)) and compare(m,n,F(b,scale))
    while b-a > 1:
        h = (a+b)//2
        if compare(m,n,F(h,scale)):
            b = h
        else:
            a = h
    print(f"k={k}, offset={n}   0.{a:015d} < crossing < 0.{b:015d}")

assert moments(1,1)[:2] == [F(5,36),F(1,18)]
assert moments(2,1)[:2] == [F(1,18),F(7,384)]
assert F(1,18)+7*F(7,384) < target
assert moments(4,2)[0] > target > moments(5,2)[0]
assert compare(moments(7,2),2,F(1,4))
assert not compare(moments(8,2),2,F(1,4))
root(1,1)
for k in (5,6,7,8,32,128):
    root(k,2)
print("PASS finite rational comparisons")
