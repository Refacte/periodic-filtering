'''Absolute sums of signed geometric modes. Rational input, integer ages.
All tolerances below are absolute. The run finder never needs a test of
whether a real exponential sum is exactly zero.'''
from fractions import Fraction as F
from functools import lru_cache
from critical73 import bits,check
from certify import Box,box

@lru_cache(16384)
def power(q,j,p):
    # Floor fixed-point multiplication. Error <= (2*j-1)/2^p for j>=1.
    q=F(q)
    check(0<=q<=1 and isinstance(j,int) and j>=0 and p>=2)
    if j==0 or q==1:return Box(1)
    if q==0:return Box(0)
    unit=1<<p
    a=q.numerator*unit//q.denominator
    n=j;v=unit
    while n:
        if n&1:v=(v*a)//unit
        n//=2
        if n:a=(a*a)//unit
    return Box(F(v,unit),min(F(1),F(v+2*j-1,unit)))

def combine(v):
    d={}
    for a,q in v:
        a=F(a);q=F(q)
        check(0<=q<=1)
        d[q]=d.get(q,F())+a
    return tuple((d[q],q) for q in sorted(d) if d[q])

def runs(v,N,tol):
    '''Return disjoint [left,right) sign runs, at most max(1,len(v)).
    For every output sign s, s*value >= -tol at every assigned integer.
    The subproblem of length N-1 labels the EDGES, not the vertices.'''
    tol=F(tol)
    check(isinstance(N,int) and N>=1 and tol>0)
    v=combine(v)
    if not v:return [(0,N,1)]
    if all(a>=0 for a,q in v):return [(0,N,1)]
    if all(a<=0 for a,q in v):return [(0,N,-1)]
    if N==1:return [(0,1,1 if sum(a for a,q in v)>=0 else -1)]
    r=v[-1][1]
    # At least two different bases, so r>0. Avoid tiny absolute scales.
    u=tuple((a,q/r) for a,q in v)
    w=tuple((a*(q-1),q) for a,q in u[:-1])
    edges=runs(w,N-1,tol/(2*N))
    p=4+bits(N*sum(abs(a) for a,q in u)/tol)
    @lru_cache(None)
    def sign(j):
        b=sum((power(q,j,p)*a for a,q in u),Box(0))
        check(b.r-b.l<=tol/2)
        return 1 if b.r+b.l>=0 else -1
    shifts=[]
    for l,r,trend in edges:
        s,t=sign(l),sign(r)
        if s==t:continue
        # In a reversed bracket even arbitrary placement is safe. Use one
        # deterministic bisection rule for both orientations.
        while r-l>1:
            m=(l+r)//2
            if sign(m)==s:l=m
            else:r=m
        shifts.append((r,t))
    ans=[];s=sign(0);l=0
    for r,t in shifts:
        check(s!=t and l<r<N)
        ans.append((l,r,s));l=r;s=t
    ans.append((l,N,s))
    check(len(ans)<=len(v))
    return ans

def positive(a):
    a=box(a)
    return Box(max(0,a.l),max(0,a.r))

def model(v):
    '''Replacing boxes by lower bases and central amplitudes costs err in l1.'''
    terms=[];err=F()
    for a,q in v:
        a=box(a);q=box(q);check(0<=q.l<=q.r<1)
        b=(a.l+a.r)/2
        err+=(a.r-a.l)/(2*(1-q.r))+abs(b)*(q.r-q.l)/((1-q.l)*(1-q.r))
        terms.append((b,q.l))
    return combine(terms),err

def signature(v,p):
    '''Sign partition for a rational model, including a final infinite run.
    Its total wrong-sign mass sum max(0,-s*value) is at most 2^-p.'''
    v=combine(v)
    if not v or len(v)==1 or all(a>=0 for a,q in v) or all(a<=0 for a,q in v):
        return [(0,None,1 if not v or v[0][0]>=0 else -1)]
    q=v[-1][1];check(q<1)
    M=sum(abs(a)/(1-b) for a,b in v)
    T=p+2+bits(M)
    N=max(1, -((-T)//(1-q)))
    tol=F(1,(1<<(p+2))*N)
    a=runs(v,N,tol)
    a[-1]=(a[-1][0],None,a[-1][2])
    return a

def integral(v,l,r,p):
    '''Signed geometric sum on [l,r), r=None means infinity.'''
    v=combine(v)
    check(isinstance(l,int) and l>=0 and (r is None or (isinstance(r,int) and r>=l)))
    check(all(q<1 for a,q in v))
    if not v:return Box(0)
    d=p+4+bits(max(1,l,r or 0)*sum(abs(a)/(1-q) for a,q in v))
    y=Box(0)
    for a,q in v:
        check(0<=q<1)
        y+=(power(q,l,d)-(0 if r is None else power(q,r,d)))*(a/(1-q))
    check(y.r-y.l<=F(1,1<<p))
    return y

def plus(v,l=0,r=None,p=70):
    '''Positive-part sum for interval coefficients restricted to [l,r).'''
    u,err=model(v)
    parts=signature(u,p)
    z=Box(0)
    for a,b,s in parts:
        i=max(l,a);j=r if b is None else b if r is None else min(r,b)
        if s>0 and (j is None or j>i):z+=integral(u,i,j,p+bits(len(parts)))
    return positive(Box(z.l-err,z.r+err+F(1,1<<p)))

def absum(v,p=70):
    u,err=model(v)
    a=signature(u,p)
    x=sum((s*integral(u,l,r,p+bits(len(a))) for l,r,s in a),Box(0))
    return positive(Box(x.l-err,x.r+err+F(2,1<<p)))
