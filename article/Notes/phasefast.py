"""Certified phase and inverse. Standard library, Python 3.10+.
Keep the exponent returned by solve or risk separate. See Phase.pdf.
"""
from fractions import Fraction as Q
from math import isqrt, ceil, factorial, comb
from functools import lru_cache
from inverse import _test, _input, _exp, inverse

def _normalize(R,N=0):
    k=R.denominator.bit_length()-R.numerator.bit_length()
    t=R*(1<<k) if k>=0 else R/(1<<(-k))
    return (t,N+k) if t>=1 else (2*t,N+k+1)

def _logfloor(y,P):
    # Sum dyadic floors of 2*atanh((y-1)/(y+1)) on [1,2].
    u=y.numerator-y.denominator
    v=y.numerator+y.denominator
    a,b=u,v
    s=0
    for j in range(P):
        s+=(a<<(P+1))//((2*j+1)*b)
        a*=u*u
        b*=v*v
    return s

@lru_cache(maxsize=1)
def _coeff(m):
    q=(1<<(2*m))*factorial(m)*factorial(m+1)
    c=[0]
    for i in range(1,m+1):
        n=i+1
        val=(-1)**n*(q//(n<<n))*(n-1)
        for k in range((n+1)//2,i):
            val-=(c[k]>>(n-k))*comb(k,n-k)
        c.append(2*val//i)
    return tuple(c),q

def _poly(c,x,P):
    a=0
    for i,u in enumerate(reversed(c)):
        a=a*x+(u<<(i*P))
    return a

def profile(t,d):
    """Enclose Phi(t) by a dyadic center plus or minus 2^-d."""
    if not isinstance(t,(int,Q)) or not 1<=t<=2 or not isinstance(d,int) or d<4:
        raise ValueError('exact 1<=t<=2 and integer d>=4 required')
    t=Q(t)
    m=(d+9)//2
    M=32*m
    P=d+6*M.bit_length()+24
    H=1<<P
    k=(P-1).bit_length()
    # Start in y coordinates, at escape rate 2^k t.
    y=int(2*H*_exp(t*(1<<k),P))
    for _ in range(k+2+M):
        y=isqrt((2*y-H)*H-1)+1
    b=y-H
    a=-H
    for _ in range(M):
        a+=a*a//(2*H)
    c,q=_coeff(m)
    z,n=_normalize(Q(-a,b))
    logs=_logfloor(z,P)-n*_logfloor(Q(2),P)
    value=(Q(2*H,b)-Q(2*H,a)+Q(logs,H)
           +Q(_poly(c,b,P)-_poly(c,a,P),q<<(m*P))-2*M-2)
    unit=1<<d
    center=Q(value*(unit*16)//1,unit*16)
    return center-Q(1,unit),center+Q(1,unit)

def _pi(D):
    h=1<<D
    p=4*sum(Q((-1)**j,(2*j+1)*u**(2*j+1)) for u in (2,3) for j in range(D))
    floor=int(p*h)
    return Q(floor-1,h),Q(floor+2,h)

def window(t,J,b):
    """For normalized input 1<=t<=2 and J>=9, return a rigorous inverse window.
    It may still need refinement. Use solve for a guaranteed relative width.
    """
    if not isinstance(t,(int,Q)) or not 1<=t<=2 or not isinstance(J,int) or J<9 or not isinstance(b,int) or b<1:
        raise ValueError('exact 1<=t<=2, integer J>=9, b>=1 required')
    p,q=_pi(b+16)
    l,u=(2*p/(J+3))**2,(2*q/J)**2
    if J<20 or u<=l*(1+Q(1,1<<b)):return l,u
    d=min(b+8,2*J.bit_length()+2)
    a,c=profile(t,d)
    r=Q(1000,J*J)
    left=max(J,J+a-q*q/(3*J)-r)
    right=min(J+3,J+c-p*p/(3*J)+r)
    return (2*p/right)**2,(2*q/left)**2

def solve(R,N,b,mode='auto',stats=None):
    """As inverse(R,N,b), with an accelerated starting window for J>=9.
    stats is an optional mutable [single_steps, jumps, bisection_trials].
    """
    if not isinstance(R,(int,Q)) or R<=0 or not isinstance(N,int) or N<0 or not isinstance(b,int) or b<1:
        raise ValueError('exact positive R, integer N>=0 and b>=1 required')
    if mode not in ('auto','fast','plain'):raise ValueError('unknown mode')
    t,J=_normalize(Q(R),N)
    if J<9 or mode=='plain':
        return inverse(R,N,b,mode,stats)
    l,u=window(t,J,b)
    if u<=l*(1+Q(1,1<<b)):return l,u,0
    D=b+16
    k=D.bit_length()
    if t*(1<<(k-1))>=D:k-=1
    s=J+k
    P=D+2*(s+2).bit_length()
    H=1<<P
    cut=ceil(2*_exp(t*(1<<k),D)*H)
    a=l*H//1
    c=ceil(u*H)
    while c-a>1:
        mid=(a+c)//2
        if stats is not None:stats[2]+=1
        if _test(mid,P,s,cut,mode,stats):c=mid
        else:a=mid
    return Q(a-6,H)/(1+Q(128,1<<D)),Q(c,H),0

def risk(p,n,b,mode='auto',stats=None):
    """Physical enclosure with the same assumptions as Theorem 31."""
    B,h=_input(p,n,b)
    l,u,e=solve(B,n-1,b+4,mode,stats)
    f=_exp(80*p+Q(1,1<<(b+8)),b+16)
    return l/f,u*f,e,h

