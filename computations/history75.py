"""Rational startup brackets for arbitrary banks. All horizons are *whole
periods* k>=1. D = 2A in the paper. No LP, floating point, or root comparisons.
"""
from fractions import Fraction as F
from math import ceil, isqrt
from functools import lru_cache
from certify import Box,box
from critical73 import check,parse,bits

@lru_cache(maxsize=16384)
def _exp(x,p):
    """Outward dyadic interval via alternating series and squaring."""
    check(x>=0 and p>=4)
    if x==0: return Box(1)
    if x>=p: return Box(0,F(1,1<<p))
    k=bits(x)
    M=1<<(p+k+6)
    y=x/(1<<k)
    # Consecutive upper and lower Taylor sums until sufficiently close.
    t=s=F(1)
    i=0
    while t*M>=1:
        i+=1
        t*=y/i
        last,s=s,s+(-t if i%2 else t)
    a=min(last,s)*M//1
    b=ceil(max(last,s)*M)
    for _ in range(k):
        a=a*a//M
        b=(b*b+M-1)//M
    check(0<=a<=b and (b-a)*(1<<p)<=M)
    return Box(F(a,M),F(b,M))

def expneg(x,p=260):
    x=box(x)
    return Box(_exp(x.r,p).l,_exp(x.l,p).r)

def bank(poles):
    rates=tuple((parse(c),parse(z)/3) for c,z in poles)
    check(all(c>0 and l>0 for c,l in rates) and sum(c for c,l in rates)==1)
    return rates

def T(rates,x,p=260,beta=0):
    """Enclose T(x)+beta P(x) for nonnegative rational arguments."""
    check(x>=0 and beta>=0)
    return sum((c*(1+l*beta)/(l*l)*expneg(x*l,p) for c,l in rates),Box(0))

def taper(k,D):
    """Minimize s/2+D/s over s=1,3,4,...,3k."""
    D=F(D)
    H=3*k
    t=min(H,isqrt(int(2*D)))
    return min((F(s,2)+D/s,s) for s in range(max(1,t-2),min(H,t+2)+1) if s%3!=2)

def sharp_lower(B,k,D,p):
    # Theorem AK. Round L upward. Only nonnegative exponential arguments.
    D=F(D)
    H=3*k
    cost,s=taper(k,D)
    t=isqrt(int(4*D))
    if t*t<4*D:t+=1
    a=max(0,H-s-8-t)
    out=T(B,H,p,cost).l
    for c,l in B:
        n=expneg(H*l,p)
        out-=c*(n.r/2+(D+1)*(expneg(a*l,p).r-n.l))
    return out

def bracket(poles,A,eps,shift=F(97,125),sharp=True):
    """Return a lower bound and certified sufficient period count for the
    *optimum*. shift=.776 uses the dip lemma. shift=1.2 uses old geometry only.
    The lower test and the sufficient test are one-sided even on equality."""
    check(shift in (F(97,125),F(6,5)))
    A,eps=parse(A),parse(eps)
    check(A>=0 and eps>0)
    B=bank(poles); D=2*A
    nu=min([F(1)]+[l for c,l in B])
    delta=eps*nu/128
    p=max(20,bits(sum(c*(1+(D+1)*l)/(l*l) for c,l in B)/delta)+3)
    def low(k):
        t=T(B,3*k+shift,p)
        check(t.r-t.l<=delta)
        return t.l>eps or (sharp and sharp_lower(B,k,D,p)>eps)
    def high(k):
        cost,_=taper(k,D)
        t=T(B,3*k,p,cost)
        check(t.r-t.l<=delta)
        return t.r<=eps
    a,b=0,1
    while low(b):a,b=b,2*b
    while b-a>1:
        mid=(a+b)//2
        if low(mid):a=mid
        else:b=mid
    left=b
    if high(left):return left,left
    a,b=left,left+1
    while not high(b):a,b=b,left+2*(b-left)
    while b-a>1:
        mid=(a+b)//2
        if high(mid):b=mid
        else:a=mid
    if sharp:
        # Additional witnessed failures can shrink even a wide band.
        a=left-1
        while b-a>1:
            mid=(a+b)//2
            if low(mid):a=mid
            else:break
        left=a+1
    return left,b

if __name__=='__main__':
    cases=[
        ([('1','1')],'0','.001'),
        ([('1/2','5'),('1/2','8')],'1/4','1e-14'),
        ([('1/2','1e-20'),('1/2','6')],'1/50','1e-7'),
        ([('1/3','1e-4'),('1/3','3.5'),('1/3','9')],'2','1e-7'),
        ([('1/2','1e-10'),('1/2','1e6')],'1e6','1e-9'),
        ([('1e-59','1e-30'),('1/2','1'),(F(1,2)-F('1e-59'),'2')],'1/2','1e-9')]
    for p,a,e in cases:
        l,r=bracket(p,a,e)
        old=bracket(p,a,e,F(6,5),sharp=False)
        check(l<=r and old[0]<=r and l<=old[1])
        if parse(a)<=F(1,2):check(r-l<=1 and old[1]-old[0]<=1)
        print('PASS A',a,'epsilon',e,'periods',l,r,'width',r-l)
    for k in range(1,50):
        for d in (F(),F('1.5'),F(55),F('2.318'),F(10000)):
            check(taper(k,d)==min((F(j,2)+d/j,j) for j in range(1,3*k+1) if j%3!=2))
    print('PASS discrete taper search')
