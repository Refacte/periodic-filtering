"""Validated lag location. Run using python-flint 0.9.0 with assertions enabled.
Each input pole is (natural rate, amplitude [, integer exponent of two]).
Use positive exact decimal or rational strings. No mass normalization needed.
"""
from fractions import Fraction as Q
from functools import lru_cache
from flint import arb,ctx
if not __debug__: raise RuntimeError("Enable assertions")

def check(x,reason):
    if not x: raise ValueError(reason)

def rational(x):
    return Q(x) if type(x) is int or isinstance(x,Q) else Q(str(x))

def ball(x):
    if isinstance(x,arb): return x
    r=rational(x)
    return arb(r.numerator)/r.denominator

def parse(poles):
    rows={}
    for pole in poles:
        check(len(pole) in (2,3),'expected 2 or 3 values per pole')
        r,A=map(rational,pole[:2])
        k=pole[2] if len(pole)==3 else 0
        check(r>0 and A>0 and type(k) is int,'nonpositive rate/amplitude or noninteger exponent')
        rows.setdefault(r,[]).append((A,k))
    check(len(rows)>0,'empty input')
    return sorted(rows.items())

def terms(data):
    out=[]
    for r,items in data:
        t=ball(r)
        a=sum(ball(b)*arb(2)**k for b,k in items)
        q=(-t).exp()
        c=a*(1-q*(1+t))/t**2
        check(c.is_finite() and c>0,'increase precision for the cell moment')
        out.append((t,a,c))
    return out

def screen(poles,bits=128,maxtries=12):
    """A guaranteed superset. Every returned integer is a candidate only."""
    data=parse(poles)
    old=ctx.prec
    try:
        for h in range(maxtries):
            ctx.prec=bits*(2**h)
            try: return _screen(terms(data))
            except ValueError: pass
        raise ValueError('insufficient precision for screening')
    finally:ctx.prec=old

def _screen(rows):
    count=0
    @lru_cache(None)
    def weights(j):
        return [c*(-t*j).exp() for t,_,c in rows]
    def low(l,j):
        nonlocal count
        count+=1
        w=weights(j)
        s,f=sum(w[:l]),sum(w[l:])
        if 2*s < 3*f:return True
        check(3*s>2*f,'uncertain cut')
        return False
    cuts=[]
    for l in range(1,len(rows)):
        if not low(l,0):
            cuts.append(0)
            continue
        a,b=0,1
        while low(l,b):a,b=b,b*2
        while b>a+1:
            j=(a+b)//2
            if low(l,j):a=j
            else:b=j
        cuts.append(b)
    raw=sorted({j for b in cuts if b for j in range(max(2,b-1),b+3)})
    def R(j):return sum(weights(j-1))/sum(weights(j))
    def possible(j):
        t=R(2 if j==3 else max(1,j-2))
        if t<=2400 or t<=30*R(j+1):return False
        return True
    keep=[j for j in raw if possible(j)]
    return dict(cuts=cuts,raw=raw,candidates=keep,comparisons=count,
                moments=weights.cache_info().currsize,bits=ctx.prec)

def constants(rows,n):
    K=[];m=[];hat=[arb(0)];p=[]
    for j in range(n+1):
        cur=[(t,a*(-t*j).exp(),c*(-t*j).exp()) for t,a,c in rows]
        p.append(sum(a for _,a,_ in cur))
        m.append(sum(c for _,_,c in cur))
        if j:
            hat.append(m[j-1]+sum(a*(t+(-t).expm1())/t**2 for t,a,_ in cur))
        if j<n: K.append([(t,a/t**2,(-t).expm1()) for t,a,_ in cur])
    return K,m,hat,p

def signs(cell,x,y,steps):
    """Enclose A and B. Require a certified interior negative point."""
    def ev(v):
        return x*(1-v)+y*v+sum(c*((-t*v).expm1()-v*q) for t,c,q in cell)
    # Both crossings may crowd one endpoint.
    for k in range(1,steps+1):
        w=arb(2)**(-k)
        if ev(w)<0:c=w;break
        if k>1 and ev(1-w)<0:c=1-w;break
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

def verify(poles,box,bits=192,steps=74):
    """Check a proposed box from scratch. Failure is inconclusive."""
    poles=list(poles)
    old=ctx.prec
    try:
        ctx.prec=bits
        sc=screen(poles,bits)
        check(all(type(j) is int for j in box['active']),'noninteger index')
        n=box['n'];I=set(box['active']);C=set(sc['candidates'])
        check(type(n) is int and n>=5 and n>max(C,default=0)+1,'cut or coverage')
        check(I<=C and all(i+1 not in I for i in I),'invalid proposed active set')
        K,m,M,p=constants(terms(parse(poles)),n)
        free=[j for j in range(n+1) if j not in I]
        lo,hi={},{}
        for j in free[1:-1]:
            a,b=box['bounds'][str(j)]
            lo[j],hi[j]=ball(a),ball(b)
            check(lo[j].is_finite() and hi[j].is_finite() and lo[j]<hi[j],'width')
        lo[0]=hi[0]=arb(0)
        if box.get('tail')=='slow':
            check(p[n]>ball('.98')*p[n-4],'tail test')
            lo[n],hi[n]=arb(0),ball('.16')*p[n]
        else:lo[n],hi[n]=-m[n-1],2*m[n]
        def full(y):
            z=y.copy()
            for j in I:z[j]=(z[j-1]+z[j+1]-M[j])/2
            return z
        def F(x):
            arcs=[signs(K[j],x[j],x[j+1],steps) for j in range(n)]
            return {j:arcs[j-1][1]+arcs[j][0] for j in range(1,n)}
        for phase in range(2):
            f=F(full({j:(hi if (l+phase)%2 else lo)[j] for l,j in enumerate(free)}))
            for l,j in enumerate(free[1:-1],1):
                g=f[j]+sum(f[k]/2 for k in (j-1,j+1) if k in I)
                check(g>0 if (l+phase)%2 else g<0,('face',phase,j,str(g)))
        low,high=full(lo),full(hi)
        for j in C-I:
            check(M[j]+2*low[j]-high[j-1]-high[j+1]>0,('inactive',j))
        depths={}
        for j in sorted(I):
            def depth(x):
                return (signs(K[j-1],x[j-1],x[j],steps)[1]+signs(K[j],x[j],x[j+1],steps)[0])/2
            lower,upper=depth(low),depth(high)
            check(lower>0,('active',j,str(lower)))
            depths[j]=lower.union(upper)
        return depths
    finally:ctx.prec=old

def locate(poles,width,box=None,bits=192,steps=74):
    check(rational(width)>=0,'negative width')
    poles=list(poles)
    s=screen(poles,bits)
    if not s['candidates']:return dict(s,required=[],unresolved=[])
    if box is None:return dict(s,required=[],unresolved=s['candidates'])
    d=verify(poles,box,bits,steps)
    old=ctx.prec
    try:
        ctx.prec=bits
        w=ball(width)
        req=[j for j in d if d[j]>w]
        undecided=[j for j in d if j not in req and not (d[j]<=w)]
        return dict(s,required=req,unresolved=undecided,depths={j:x.str(18) for j,x in d.items()})
    finally:ctx.prec=old

if __name__=='__main__':
    import json,argparse
    from pathlib import Path
    cmd=argparse.ArgumentParser(description='Locate indispensable lags on the half-line.')
    cmd.add_argument('--case',type=int,default=11,help='Index in lagboxes.json (1 to 11)')
    cmd.add_argument('--input',help='JSON file with poles and optional box')
    cmd.add_argument('--width',default='0',help='D = twice the noise radius')
    cmd.add_argument('--screen',action='store_true',help='Return a superset only')
    cmd.add_argument('--fit',type=int,metavar='N',help='Try numerical proposals on N cells')
    args=cmd.parse_args()
    if args.input:q=json.loads(Path(args.input).read_text('utf8'),parse_float=str)
    else:
        check(1<=args.case<=11,'case index')
        q=json.loads(Path(__file__).with_name('lagboxes.json').read_text('utf8'))[args.case-1]
    p=q['poles']
    trial=None if args.screen else q.get('box')
    if args.fit and not args.screen:
        from propose import find
        try:trial=find(p,args.fit)
        except (ArithmeticError,ValueError,RuntimeError) as e:
            print('Proposal failed. Returning screen only.',e)
            trial=None
    print(json.dumps(locate(p,args.width,trial,bits=384,steps=135),indent=2))
