"""Soft alternating-corner certificate. No optimizer dependency.
Use rational strings. The output is for the named site only.
"""
from gap import prepare,ball,check,constants,arb,ctx
from locate import rational
import json
def signs(cell,x,y,steps):
    """Enclose A and B. Require a certified interior negative point."""
    def ev(v):
        return x*(1-v)+y*v+sum(c*((-t*v).expm1()-v*q) for t,c,q in cell)
    # A narrow negative arc need not contain a dyadic distance from the edge.
    a=arb(0);b=arb(1)
    for _ in range(steps):
        c=(a+b)/2
        if ev(c)<0:break
        slope=y-x-sum(C*(t*(-t*c).exp()+q) for t,C,q in cell)
        if slope<0:a=c
        elif slope>0:b=c
        else:raise ValueError("ambiguous minimum")
    else:raise ValueError("no certified negative anchor")
    def length(reverse,b):
        if b<=0:return arb(0)
        left=arb(0);right=1-c if reverse else c
        for _ in range(steps):
            t=(left+right)/2
            y=ev(1-t if reverse else t)
            if y>0:left=t
            elif y<0:right=t
            else:
                a=(left+t)/2;d=(right+t)/2
                if (ev(1-a if reverse else a)>0 and ev(1-d if reverse else d)<0):
                    left,right=a,d
                else:break
        return left.union(right)
    a,b=length(False,x),length(True,y)
    return a*(2-a)+b*b-ball('1/2'),b*(2-b)+a*a-ball('1/2')

def pos(a):
    return a.max(arb(0))

def verify(poles,k,tol,w,bits=384,steps=144,*,strengthened=False):
    old=ctx.prec
    try:
        ctx.prec=bits
        rows,q,quick,sc=prepare(list(poles))
        check(type(k) is int and k>=0 and rational(tol)>0,'index or tolerance')
        try:label=str(tol)
        except ValueError:label=hex(tol.numerator)+'/'+hex(tol.denominator)
        if k not in sc['retained']:
            return dict(index=k,method='screen',depth='0',cells=0)
        if w is None:
            ub=(6*q(k))**4
            check(ub<ball(tol),'window needed')
            lb=arb(0)
            if quick(k-1):
                def p0(v):return sum(a*(-t*v).exp() for t,a,c in rows)
                lb=(p0(k+2)/(256*p0(k-ball('1/16'))))**4-16*q(k-2)
            return dict(index=k,depth='0',method='drop',cells=0,zero=False,
                        error_lt=label,positive=bool(lb>0),upper=ub.str(10))
        b=w['start']; n=w['length']; r=w['pairs']
        check(all(type(i) is int for i in (b,n,r)) and 0<=b<k<b+n and n>=5
              and (b+n)%2==1 and r>=0 and (not b or b%2),'indices')
        a=b+2*r
        check(a<k and (not r or b>0),'interface')
        # The coordinate unit is the first pole at k.
        unit=rows[0][1]*(-rows[0][0]*k).exp()
        check(unit.is_finite() and unit>0,'unit')
        cur=[(t,A*(-t*b).exp()/unit,c*(-t*b).exp()/unit) for t,A,c in rows]
        K,m,M,p=constants(cur,n)
        f0=f1=delta=arb(0)
        if r:
            check(2400*q(a)<=1,'ordinary interface')
            f0=f1=2*q(b-1)
            delta=3*q(a-1)*ball('3/5')**r
        elif b:
            check(quick(b),'constant input')
            f0=6*q(b-1) if b>=3 and 2400*q(b-2)<=1 else 12*q(b-1)
            if 2400*q(b)<=1:f0=3*q(b-1)
        I=set(w['active'])
        C=set(range(1,2*r,2))|{i-b for i in sc['retained'] if a<i<b+n}
        check(all(type(i) is int for i in I) and I<=C and len(I)==len(w['active']),'active')
        free=[i for i in range(n+1) if i not in I]
        lo={};hi={}
        if not b:lo[0]=hi[0]=arb(0)
        for j in free[int(b==0):-1]:
            lo[j],hi[j]=map(ball,w['bounds'][str(j)])
            check(lo[j].is_finite() and hi[j].is_finite() and lo[j]<hi[j],'bounds')
        if w.get('slow'):
            check(p[n]>ball('.98')*p[n-4],'tail')
            lo[n],hi[n]=arb(0),ball('.16')*p[n]
        else:lo[n],hi[n]=-m[n-1],2*m[n]
        def full(y):
            return y|{i:(y[i-1]+y[i+1]-M[i])/2 for i in I}
        def grad(x,flip):
            ab=[signs(K[i],x[i],x[i+1],steps) for i in range(n)]
            f=[ab[0][0]+(f1 if flip else f0)-ball('.5')]
            f+=[ab[i-1][1]+ab[i][0] for i in range(1,n)]
            if r:f[2*r]+=delta*(-1)**(free.index(2*r)+flip)
            return f
        for flip in (0,1):
            f=grad(full({j:(hi if (l+flip)%2 else lo)[j] for l,j in enumerate(free)}),flip)
            for l,j in enumerate(free[:-1]):
                if b or j:
                    g=f[j]+sum(f[i]/2 for i in (j-1,j+1) if i in I)
                    check((-1)**(l+flip)*g<0,('face',b+j,flip,str(g)))
        low,high=full(lo),full(hi)
        from functools import lru_cache
        @lru_cache(None)
        def local(i):
            def inv(j):
                l,z=signs(K[j],high[j],high[j+1],steps)
                width=(1-l-z)/2
                check(width>0,'arc width')
                return 1/(p[j+1]*width)
            return (2 if strengthened else 4)*(inv(i-1)+inv(i)).sqrt()
        A=T=arb(0)
        neg=[]
        price=arb(0)
        for j in sorted(C):
            if j in I:
                def d(x):
                    return (signs(K[j-1],x[j-1],x[j],steps)[1]+signs(K[j],x[j],x[j+1],steps)[0])/2
                u,v=d(low),d(high)
                if b+j==k:price=u.union(v)
                if not u>=0:
                    check(j>2*r,'prefix multiplier')
                    # The preceding physical index may be zero (fixed).
                    B=M[j]+4*m[j]+(m[j-2] if j>=2 else arb(0))+m[j]
                    if j==1: # a free start has positive true height
                        check(b>0 and quick(b),'left cap')
                    A+=pos(-u)*B
                    neg.append(['multiplier',b+j])
            else:
                z=M[j]+2*lo[j]-hi[j-1]-hi[j+1]
                if not z>=0:
                    check(j>2*r,'prefix slack')
                    T+=pos(-z)*local(j)
                    neg.append(['slack',b+j])
        rad=arb(0)
        if neg:rad=local(k-b)*(T.upper()/2+(A.upper()+T.upper()**2/4).sqrt())
        total=price+arb(0,rad.upper())
        check(total.is_finite(),'nonfinite depth')
        # Verify a decimal midpoint as actually returned, including conversion.
        mid=total.mid().str(max(18,bits//4),radius=False)
        err=abs(total-ball(mid))
        check(err<ball(tol),('soft wide' if neg else 'wide',err.str(6)))
        return dict(index=k,depth=mid,error_lt=label,enclosure=total.str(17),
                    positive=bool(total>0),zero=not neg and k-b not in I,
                    soft=neg,method='log' if r else ('cut' if b else 'origin'),
                    pairs=r,cells=n,interface=a,defect=rad.str(6),radius=err.upper().str(8))
    finally:ctx.prec=old

if __name__=='__main__':
    from pathlib import Path
    import sys
    for case in json.loads(Path(sys.argv[1]).read_text(),parse_float=str):
        print(verify(**case))
