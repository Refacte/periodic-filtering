"""Bounded adaptive search for individual half-line prices. A failed budget
is inconclusive. Every claimed radius is rechecked by sparsedual.verify.
"""
from fractions import Fraction as Q
from adapt import propose
from sparsedual import ctx,arb,check,prepare,ball,verify,rational
from soft import verify as softcheck

def trial(poles,k,r,tail,digits,active,origin=False):
    """Tail counts cells after k. A probe uses 2*r cells before k-1."""
    b=0 if origin else k-1-2*r
    guard='1e-'+str(digits-34)
    n=k-b+tail
    y=propose(poles,k,b,n,0,active,digits,guard,point='half-line')
    if r:
        box=propose(poles,k,b,2*r,0,[],digits,guard,fixed=y[:2*r+1])
    b+=2*r
    keep=prepare(poles)[3]['retained']
    w=dict(start=b,kept=sorted({i-b for i in keep if b<i<k+tail}|{k-b}),heights=y[2*r:])
    if r:w['probe']=dict(pairs=r,bounds=box)
    return dict(poles=poles,k=k,w=w,physical=True,accelerated=True,robust=True,
                bits=5*digits+64,steps=2*digits+32)

def search(poles,k,tol,levels=8,maxcells=500):
    """Return checked result, replay inputs, and search trace. Positive rational tol.
    Limits apply per trial. Precision, proposal retries and screens are separate."""
    old=ctx.prec
    try:
        poles=list(poles)
        check(type(k) is int and k>=0 and 0<rational(tol)<=1,'query')
        ctx.prec=448
        rows,q,quick,sc=prepare(poles)
        if k not in sc['retained'] or (6*q(k))**4<ball(tol):
            c=dict(poles=poles,k=k,tol=tol,w=None,bits=448)
            return softcheck(**c),c,[]
        direct=quick(k-1)
        origin=k<=4 or not direct
        r=0
        t=33
        digits=74
        log=[]
        for level in range(levels):
            if 2*r>=k-3 or k<=2*r+4:
                r=0;origin=True
            width=(k if origin else 2*r+1)+t
            if width>maxcells:break
            left=0 if origin else k-1
            other=[j for j in sc['retained'] if left<j<k+t and j!=k]
            offers=[];seen=set()
            for face in ([k]+other,other,[k],[]):
                if tuple(face) in seen:continue
                seen.add(tuple(face))
                try:
                    c=trial(poles,k,r,t,digits,face,origin)
                    v=verify(**c)
                    if v['negative_slacks']:
                        c2=c|{'w':c['w']|{'project':True}}
                        v2=verify(**c2)
                        if arb(v2['radius']).upper()<arb(v['radius']).upper():v,c=v2,c2
                    e=arb(v['radius']).upper()
                    log.append([width,r,t,digits,face,v['radius'],v['left'],v['tail'],v['dual_gap']])
                    if e<ball(tol):
                        c.update(tol=tol)
                        return verify(**c),c,log
                    A,B,G=[arb(v[x]).upper() for x in ('left','tail','dual_gap')]
                    offers.append((e,A,B,G))
                    if G<=(A+B)/100:break
                except (ArithmeticError,ValueError) as exc:
                    log.append([width,r,t,digits,face,'inconclusive',str(exc)[:100]])
            if not offers:
                digits+=32
                if not origin and not r:r=4
                continue
            e,A,B,G=min(offers,key=lambda x:x[0])
            # Diagnose only. The proof of any output is independent of this policy.
            if G>=A.max(B):
                digits+=32
            elif A>B and not origin:
                r+=4 if r else 8
            else:
                t+=18
        raise ValueError(('adaptive budget exhausted',log))
    finally:ctx.prec=old

