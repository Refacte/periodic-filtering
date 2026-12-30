"""Exact dimension budgets for a requested number of absolute bits.
These are conservative real optimization dimensions, not iteration counts.
"""
from fractions import Fraction as F
import sys
if not __debug__:raise RuntimeError('Enable assertions')

def dimension(a):
    if type(a) is not int or a<0:raise ValueError('expected nonnegative integer bits')
    T=505*(3*a+13)+334
    T+=1-T%2
    p=72*4800**2*10**12*2**(4*a+12)
    def ok(r):return p*3**r<=5**r
    l,h=0,1
    while not ok(h):l,h=h,h*2
    while h>l+1:
        m=(l+h)//2
        if ok(m):h=m
        else:l=m
    assert h>0 and ok(h) and not ok(h-1)
    assert T%2==1 and T>=505*(3*a+13)+334
    return h,T,T+4+2*h

from cuts import rational,finite,integral,ball,ctx,arb,terms,parse,exact,constants,check
from functools import lru_cache

def record(poles,k,tol):
    """Select the finite problem. No matrices constructed here."""
    check(type(k) is int and k>=0 and 0<rational(tol)<=1,'index/tolerance')
    poles=list(poles)
    data=parse(poles)
    a=0
    while F(1,2**a)>rational(tol):a+=1
    tau=F(1,2**a);theta=tau**3/4096
    try:label=str(tol)
    except ValueError:label='2^(-'+str(a)+')'
    def skip(why):return dict(index=k,depth='0',error_lt=label,method=why,cells=0)
    if not k or k%2:return skip('parity')
    old=ctx.prec
    try:
        ctx.prec=128
        while True:
            try:
                rows=terms(data)
                @lru_cache(None)
                def m(i):return sum(c*(-t*i).exp() for t,A,c in rows)
                def q(i):return m(i+1)/m(i)
                def p(i):return sum(A*(-t*i).exp() for t,A,c in rows)
                if q(k)<ball(tau)/6:return skip('small')
                check(q(k)>ball(tau)/12,'precision')
                if k>=4:
                    if q(k-3)>ball('.000729')/ball('1.75'):return skip('drop')
                    check(q(k-3)<ball('1/2400'),'precision')
                r,T,_=dimension(a)
                b=0 if k<4+2*r else k-3-2*r
                P=p(k+1)
                check(P>0 and P.is_finite(),'density')
                n=k+T
                # A short record needs only the endpoint test in the proof.
                if p(n-1)<ball(theta)*P:
                    i,j=0,(T-1)//2
                    while j>i+1:
                        l=(i+j)//2
                        if p(k+2*l)<ball(theta)*P:j=l
                        else:i=l
                    n=k+1+2*j
                C=[]
                for i in range(b+1 if b else 2,n,2):
                    if i>=k+4:
                        if 600*q(i-3)>1:break
                        check(500*q(i-3)<1,'precision')
                    C.append(i-b)
                check(k-b in C,'target')
                return dict(index=k,start=b,cells=n-b,kept=C,bits=a,precision=ctx.prec,
                            method='cuts',error_lt=label)
            except ValueError as exc:
                if str(exc) not in ('precision','density','increase precision for the cell moment'):raise
                ctx.prec*=2
            except ZeroDivisionError:ctx.prec*=2
    finally:ctx.prec=old

def guaranteed(poles,k,tol,limit):
    """Opt in with limit=None for unrestricted dense work.
    Set an integer limit to reject large records before matrix allocation.
    Rescales by a common power of two at the first cell. Extreme exponents can exhaust memory.
    """
    poles=list(poles)
    a=record(poles,k,tol)
    if not a['cells']:return a
    n=a['cells'];b=a['start'];i=k-b
    check(limit is None or n<=limit,('record exceeds budget',n))
    old=ctx.prec
    try:
        ctx.prec=a['precision']
        tau=F(1,2**a['bits'])
        rows=terms(parse(poles))
        value=sum(A*(-t*b).exp() for t,A,c in rows)
        mant,ex=value.mid().man_exp()
        shift=int(ex)+int(mant).bit_length()-1
        poles=[(t,A,e-shift) for t,l in parse(poles) for A,e in l]
        rows=terms(parse(poles))
        P=sum(A*(-t*(k+1)).exp() for t,A,c in rows)
        eps=min(F(1),tau**3*exact(P.lower())/4096)
        out=finite(poles,b,n,a['kept'],eps)
        x=([F(0)] if not b else [])+out['x']+[F(0)]
        while True:
            try:
                rows=terms(parse(poles))
                K=constants([(t,A*(-t*(k-1)).exp(),c*(-t*(k-1)).exp()) for t,A,c in rows],2)[0]
                u,v,z=map(ball,x[i-1:i+2])
                _,_,l=integral(K[0],u,v,ball(tau)/1024)
                _,w,_=integral(K[1],v,z,ball(tau)/1024)
                price=(l+w)/2
                if price.rad()<ball(tau)/8:
                    z=max(F(0),exact(price.mid()))
                    try:answer=str(z)
                    except ValueError:
                        den=16<<a['bits']
                        answer=hex(int(z*den))+'/'+hex(den)
                        a['encoding']='hexadecimal quotient, rounded down within tau/16'
                    a.update(depth=answer,iterations=out['iterations'],scale_exponent=shift)
                    return a
            except ArithmeticError:pass
            ctx.prec*=2
    finally:ctx.prec=old
