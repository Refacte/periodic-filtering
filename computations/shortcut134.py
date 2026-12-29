"""Exact suffix formula for Section 954 and rational maxima.
Run python -B shortcut134.py from the computations directory. The arithmetic examples
check the general proof, without assuming any unknown physical coefficient.
"""
from fractions import Fraction as F
from math import prod
assert __debug__
rho=F(1,4096)
def pencil(t):
    return prod(t*t-d*d for d in range(1,12,2))
def ratio(k):
    return F(k-21,k+3)
def begin(h,k):
    assert k>=h>=272 and (k-h)%2==0
    m=(k+12)//2
    return max(h,m-(m-k)%2)
def H(m):return 6*sum(F(1,v) for v in range(m,2*m+1))
def check(h0,limit,lo,hi):
    m=(h0+1-9)//2 if h0%2==0 else (h0-9)//2
    height=H(m)
    assert F(lo)<height<F(hi)
    best=(F(0),0,0)
    for h in (h0,h0+1):
        # Drop the first edge only by the original exact product rule.
        p,u,j=F(1),F(0),h
        for k in range(h,2049,2):
            p*=ratio(k)
            u+=F(12,k-9)
            while p<=rho*ratio(j):
                p/=ratio(j)
                u-=F(12,j-9)
                j+=2
            assert j==begin(h,k) and (j==h or p<=rho) and p>rho*ratio(j)
            assert p==F(pencil(j-10),pencil(k-8))
            assert (p<=rho)==(k>=2*j-12)
            assert 0<u<=height
            best=max(best,(u,j,k))
    j,k=limit
    assert best==(height,j,k)
    assert prod(ratio(v) for v in range(j,k+1,2))<=rho
    assert prod(ratio(v) for v in range(j+2,k+1,2))>rho
    print('PASS starts',h0,h0+1,'maximizing suffix',j,k,'weight between',lo,hi)
for t in list(range(262,1024))+[10**18,10**50]:
    assert pencil(2*t-1)<4096*pencil(t)<pencil(2*t)
    assert pencil(t+2)*(t-11)==pencil(t)*(t+13)
    for j in (t+10,t+11):
        for k in (2*j-14,2*j-13,2*j-12,2*j-11):
            if (k-j)%2==0:
                assert (4096*pencil(j-10)<=pencil(k-8))==(k>=2*j-12)
check(272,(273,537),'4.19299551433','4.19299551434')
check(323,(323,637),'4.18756071726','4.18756071727')
check(370,(371,733),'4.18375640830','4.18375640831')
assert H(132)<F('4.193') and H(157)<F('4.187561')
print('PASS twelve-factor threshold and shortest-window comparison with direct queue through 2048')

