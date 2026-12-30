"""Adaptive Newton proposals. Box proposals need soft.verify, point and prefix proposals need sparsedual.verify."""
from mpmath import mp
from gap import parse,prepare,ctx
from soft import verify

def propose(poles,k,b,n,r,active,digits,guard,*,point=None,fixed=None):
    with mp.workdps(digits):
        o=mp.mpf(0);h=mp.mpf('.5')
        def rat(q):return mp.mpf(q.numerator)/q.denominator
        raw=[(rat(t),sum(rat(A)*mp.power(2,e) for A,e in row)) for t,row in parse(poles)]
        w=[(t,A/raw[0][1]*mp.exp((raw[0][0]-t)*k)) for t,A in raw]
        def cell(j):return [(t,a*mp.exp(-t*(j+b-k))/t**2,mp.expm1(-t)) for t,a in w]
        def mom(j):return sum(c*(1-(1+t)*mp.exp(-t)) for t,c,q in cell(j))
        cur=list(map(cell,range(n+1)))
        m=list(map(mom,range(n+1)))
        M=[o]+[m[j-1]+sum(c*(t+q) for t,c,q in cur[j]) for j in range(1,n+1)]
        p=[sum(c*t*t for t,c,q in row) for row in cur]
        I={j-b for j in active};free=[j for j in range(n+1) if j not in I]
        unknown=free[int(b==0):-1];s=2*r
        cap=eps=o
        if b:
            q=m[0]/mom(-1)
            if r:
                cap=2*q
                eps=3*m[s]/m[s-1]*mp.mpf('.6')**r
            else:
                cap=(3 if 2400*m[1]<=m[0] else (6 if b>=3 and 2400*mom(-1)<=mom(-2) else 12))*q
        if point is not None:
            if point not in ('finite','half-line'):raise ValueError('single proposal mode')
            if b and not r:cap=4*m[0]/mom(-1)
        slow=p[n]>mp.mpf('.98')*p[n-4]
        ends=[o,mp.mpf('.16')*p[n]] if slow else [-m[n-1],2*m[n]]
        init=[mp.mpf('.1875')*z for z in m]
        if not b:init[0]=o
        # Approximate the short negative interval from its two root distances.
        for j in range(1,k-b,2) if b else ():
            q=m[j-1]/mom(j-2)
            L=-mp.log(q)
            a=(2*q/L)**(mp.mpf(1)/3)
            c=mp.sqrt(max(a*a-2*q,a*a/4))
            def V(d):return sum(C*(mp.expm1(t*d)-t*d) for t,C,_ in cur[j])
            slope=(V(a)-V(c))/(a-c)
            init[j]=c*slope-V(c)
            init[j-1]=m[j-1]+init[j]-slope
        for j in sorted(I|({k-b} if fixed is None else set()),reverse=True):
            if j+1<n:init[j+1]=mp.mpf('.236')*m[j+1]
            init[j]=-mp.mpf('.006')*m[j]
            init[j-1]=M[j]-init[j+1]+2*init[j]
        if fixed is not None:
            if not (b and not r and not active and len(fixed)==n+1):raise ValueError('prefix seed')
            init=list(map(mp.mpf,fixed))
        gap=mp.mpf(guard)
        stop=gap*mp.mpf('1e-6')
        def evaluate(x,phase):
            x=x[:]
            for j in I:x[j]=(x[j-1]+x[j+1]-M[j])/2
            f=[o]*(n+1);diag=f[:];cross=f[:]
            for i in range(n):
                l=i-1 if i in I else i
                d=2 if i in I or i+1 in I else 1
                A,B=x[i:i+2]
                z=[]
                for t,yes in [(o,A>0),(mp.mpf(1),B>0)]:
                    if not yes:z.append(t);continue
                    for _ in range(70):
                        val=A*(1-t)+B*t;dv=B-A
                        for u,C,Q in cur[i]:
                            a=mp.exp(-u*t)
                            val+=C*(a-1-t*Q)
                            dv-=C*(u*a+Q)
                        dt=val/dv;t-=dt
                        if not (0<t<1):raise ValueError(('outside',i))
                        if abs(dt)<stop*mp.mpf('.00001'):break
                    else:raise ValueError(('root',i))
                    z.append(t)
                    v=(t+i-l)/d
                    wt=2/abs(dv)
                    diag[l]+=wt*(1-v)**2;diag[l+d]+=wt*v*v;cross[l]+=wt*v*(1-v)
                if z[1]<=z[0]:raise ValueError(('roots',i))
                t,e=z[0],1-z[1]
                f[i]+=t*(2-t)+e*e-h;f[i+1]+=e*(2-e)+t*t-h
            if fixed is not None:f[0]+=(mp.mpf('2.25')-mp.mpf('.75')*phase)*m[0]/mom(-1)-h
            elif b:f[0]+=(cap if r else (cap*(1-phase)/2))-h
            if r:f[s]+=eps*phase*(-1)**(free.index(s)+1)
            for j in I:f[j-1]+=f[j]/2;f[j+1]+=f[j]/2
            for l,j in enumerate(free[:-1]):f[j]-=phase*(-1)**l*gap
            return f,diag,cross
        def solve(x,term,phase):
            x=x[:];x[n]=term
            for it in range(40):
                f,g,c=evaluate(x,phase)
                v=max(abs(f[j]) for j in unknown)
                if v<stop:return x
                for i,j in zip(unknown,unknown[1:]):
                    ratio=c[i]/g[i]
                    g[j]-=ratio*c[i];f[j]-=ratio*f[i]
                d=o;direction={}
                for j in reversed(unknown):
                    d=(-f[j]-c[j]*d)/g[j]
                    direction[j]=d
                for i in range(15):
                    y=x[:]
                    for j in unknown:y[j]+=direction[j]/(2**i)
                    try:
                        ff=evaluate(y,phase)[0]
                        if (fixed is not None and it<12) or max(abs(ff[j]) for j in unknown)<v:break
                    except (ArithmeticError,ValueError):pass
                else:raise ValueError(('Newton',phase,it,float(v)))
                x=y
            raise ValueError('iteration limit')
        if fixed is not None:
            ends=[solve(init,init[-1],i) for i in (-1,1)]
            return [[mp.nstr(v,digits-6) for v in sorted(y[j] for y in ends)] for j in unknown]
        x=solve(init,mp.mpf('.09375')*p[n],0)
        if point is not None:
            if point=='finite':x=solve(x,o,0)
            for j in I:x[j]=(x[j-1]+x[j+1]-M[j])/2
            return [mp.nstr(v,digits-6) for v in x]
        ends=[solve(x,ends[(len(free)-1+i)%2],2*i-1) for i in (0,1)]
        return dict(start=b,length=n,pairs=r,active=sorted(I),slow=slow,
                    bounds={str(j):[mp.nstr(v,digits-6) for v in sorted(y[j] for y in ends)] for j in unknown})

def attempt(poles,k,tol='1e-7',levels=4,verbose=False):
    """Return (checked output, replay inputs, history). Budget failure is inconclusive."""
    poles=list(poles)
    old=ctx.prec
    try:
        ctx.prec=384
        rows,q,quick,screen=prepare(poles)
        from gap import ball
        if k not in screen['retained'] or (6*q(k))**4<ball(tol):
            data=dict(poles=poles,k=k,tol=tol,w=None)
            return verify(**data),data,[]
        hist=[]
        for level in range(levels):
            tail=9+8*level
            probes=[0] if k<=4 or (level==0 and quick(k-1)) else [0,4+8*level]
            if k<=4:probes=[-1]
            for r in probes:
                if r==0:
                    if not quick(k-1):continue
                    b=k-1
                elif r<0 or k<=4+2*r:b=r=0
                else:b=k-3-2*r
                n=k+tail-b
                bits=384+128*level;steps=118+30*level
                digits=72+22*level
                other=[i for i in screen['retained'] if b+2*r<i<b+n and i!=k]
                for active in ([k]+other,other) if not other else ([k]+other,[k],other,[]):
                    try:
                        box=propose(poles,k,b,n,r,active,digits,'1e-'+str(13+7*level))
                        data=dict(poles=poles,k=k,tol=tol,w=box,bits=bits,steps=steps)
                        result=verify(**data)
                        hist.append([b,n,r,active,'pass'])
                        return result,data,hist
                    except (ArithmeticError,ValueError) as ex:
                        hist.append([b,n,r,active,str(ex)[:95]])
                        if verbose:print(hist[-1],flush=True)
                        if "'wide'" in str(ex) and active==[k] and not other:break
        raise ValueError(('unresolved within Newton budget',hist))
    finally:ctx.prec=old

if __name__=='__main__':
    import argparse,json
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('poles',help='JSON list of [rate, amplitude, optional binary exponent]')
    a.add_argument('index',type=int)
    a.add_argument('--tol',default='1e-7')
    a.add_argument('--levels',type=int,default=4)
    a.add_argument('--verbose',action='store_true')
    z=a.parse_args()
    print(json.dumps(attempt(json.loads(z.poles,parse_float=str),z.index,z.tol,z.levels,z.verbose),indent=2))
