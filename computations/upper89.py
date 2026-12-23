# Reuse the alternating boxes of band88, replacing the endpoint
# arithmetic near zero and the final acceptance criterion.
import band88 as band
from band88 import I, Q, pt, sym, check, tail, negexp, trial, choose, exp, sqrt, expm1
from functools import lru_cache

def series(z,k):
    # normalized by k!, with terminal series factor between 0 and 2
    check(z.radius()<=3*Q and k>=0)
    y=I(0,2*Q)
    for i in range(34,0,-1):
        y=1-z*y/(k+i)
    for i in range(2,k+1): y=y/i
    return y
@lru_cache(None)
def edge(x):
    a=I(x)
    s=negexp(a/2);r=s*s
    l=1/(2*(1+s));w=negexp(a*l)
    q=l*(series(a,2)-l*series(a*l,2))/(1-l+r*l)
    A=w*series(a/2,2)/2
    B=w*(series(a/2,1)-series(a/2,2))/2
    # Independent cell minima. First cell starts at zero.
    def loss(u,v):
        def P(t):return (t*t/2)*(series(a,2)-2*t*series(a*t,3))
        return 2*(P(v)-P(u))-P(I(Q))
    # Integral of F = t^2/2*(P(a)-2t*series(at,3))
    root=I(707106781186547524*Q//10**18,707106781186547525*Q//10**18+1)
    return (s,r,l,w,q,A,B),loss(I(0),root),loss(I(Q//4),I(3*Q//4))

def bounds(lo,hi):
    # Monotonicity, Section 129. F(t) is decreasing, hence so
    # are the two minimum distances by the dual sign / curvature argument.
    return [I(min(x.l,y.l),max(x.u,y.u)) for x,y in zip(edge(lo)[0],edge(hi)[0])]

def box(lo,hi):
    a=I(lo,hi)
    a0=max(a.mid(),.0001)
    xi=choose(a0,60)[0] if a0>.002 else 1/3
    eps=.012 if a0<.8 else .028 if a0<1.4 else .12 if a0<2 else .20
    mu0=min(.94,(xi+(.00094 if a0<.45 else .0019 if a0<.8 else .004 if a0<1.4 else .012 if a0<2 else .022))*exp(a0/2))
    J=7
    while .09*mu0**J>8e-6:J+=1
    q0,X,R=trial(a0,mu0,J,eps)
    J=next((j for j in range(5,J+1) if abs(X[j]-q0)<8e-6),J)
    q0,X,R=trial(a0,mu0,J,eps)
    mu=pt(mu0)
    check(0<mu.l==mu.u<Q)
    Es=[None]+[pt(x-q0) for x in X[1:J+1]]
    Es.append(-mu*Es[-1])
    s,r,l,w,q,A,B=bounds(lo,hi)
    v=l+I(Q//2)
    C=r/(2*(1+r)) if hi<=Q//2 else (2-(1+r)/negexp(a*r/(1+r)))/(a*a)
    for j,e in enumerate(Es[1:],1):
        check((e.l>0 if j%2 else e.u<0) and (q+e).l>0 and (q+e).u<C.l)
    Es[0]=-q
    def probe(i,u):
        # displacement from root l or v, stationary kernel only
        return u*((B if i else -A)+u*(w*s if i else w)*tail(a*u))
    L0=1/(2*(1+exp(-a0/2)))
    for j in range(1,J+1):
        E=Es[j]
        g=I(0)
        for side in [0,1]:
            idx=j-1+side
            x,y=Es[idx],Es[idx+1]
            for i,t in enumerate((l,v)):
                if idx==0 and i==0:u=-l
                else:
                    f=R[idx][i][0]
                    # units of g per switch distance
                    z=2*(1-f if side else f)
                    u=pt(f-(L0+i*.5)+(2*i-1)*eps*E.mid()*.19/z)
                    k=probe(i,u)+(1-t-u)*x+r*(t+u)*y
                    check(k.l>0 if j%2 else k.u<0)
                b=t+u
                check((idx==0 and not i) or (b.l>0 and b.u<Q))
                if not i:left=b
                else:check(left.u<b.l)
                g=g+(1-2*i)*u*(2-2*t-u if side else 2*t+u)
            if j%2 and idx:
                mid=pt((R[idx][0][0]+R[idx][1][0])/2-L0)
                check(left.u<(l+mid).l and (l+mid).u<b.l)
                check((probe(0,mid)+(1-l-mid)*x+r*(l+mid)*y).u<0)
        check(g.l>0 if j%2 else g.u<0)
    D=sym(Es[J])
    # tail sign after dividing through by the signed central deviation E
    margin=0.
    proposal=[]
    for side in (0,1):
        x,y=(I(Q),-mu) if side else ((-1)/mu,I(Q))
        for i,t in enumerate((l,v)):
            z=2*(1-t.mid() if side else t.mid())
            u=-((1-t)*x+r*t*y).mid()/(B if i else -A).mid()
            proposal.append((i,side,x,y,t,z,u))
            margin+=(1-2*i)*u*z
    # margin is used only to propose shifts, never as a proof.
    g=I(0)
    for i,side,x,y,t,z,u0 in proposal:
        u=pt(u0+(2*i-1)*margin*.19/z)
        b=D*u
        check(b.radius()*8<Q and (t+b).l>0 and (t+b).u<Q)
        k=u*((B if i else -A)+b*(w*s if i else w)*tail(a*b))+(1-t-b)*x+r*(t+b)*y
        check(k.l>0)
        g=g+(1-2*i)*u*(2-2*t-b if side else 2*t+b)
    check(g.l>0 and 32*D.radius()<r.l)
    return Es,mu,C

def propose(par,a,d,first):
    s,r,l,w,q,A,B=(p.mid() for p in par)
    d=d.mid()
    mu=choose(a,60)[0]/s if a>.002 else 1/3/s
    def roots(x,y):
        res=[]
        for t,S,E in [(l,-A,w),(l+.5,B,w*s)]:
            U=-((1-t)*x+r*t*y)/S
            for _ in range(9):
                b=a*d*U
                h=(expm1(-b)+b)/(b*b) if abs(b)>1e-5 else .5-b/6
                K=U*(S+d*U*E*h)+(1-t-d*U)*x+r*(t+d*U)*y
                sl=S+E*d*U*(-expm1(-b)/b if b else 1)+d*(r*y-x)
                U-=K/sl
            res.append((U,t+d*U,2/abs(sl)))
        return res
    m=5
    X=[(-mu)**j for j in range(m+2)]
    if first:X=[1]+[-.32*(-mu)**(j-1) for j in range(1,m+2)]
    for _ in range(6):
        R=[roots(X[j],X[j+1]) for j in range(m+1)]
        H=[0];F=[0]
        for j in range(1,m+1):
            (t,b,_),(v,c,_)=R[j-1]
            (u,e,_),(z,f,_)=R[j]
            g=t*(b+l)-v*(c+l+.5)+u*(2-e-l)-z*(1.5-f-l)
            D=sum(p*r*y*y for _,y,p in R[j-1])+sum(p*(1-y)**2 for _,y,p in R[j])
            L=sum(p*y*(1-y) for _,y,p in R[j-1])
            U=sum(p*r*y*(1-y) for _,y,p in R[j])
            D-=L*H[-1]
            H.append(U/D)
            F.append((-g-L*F[-1])/D)
        for j in range(m,1,-1):F[j-1]-=H[j-1]*F[j]
        for j in range(1,m+1):X[j]+=F[j]
        if max(map(abs,F))<1.e-12:break
    def rm(row):
        (u,t,_),(z,v,_)=row
        return pt(u*(l+t)-z*(v+l+.5))
    u=(1-r)*(.43 if first else .58 if d>0 else .51)
    c=X[1]*u
    return [pt(x) for x,_,_ in R[0]],[rm(row) for row in R[:4]],pt(c),[pt(x) for x,_,_ in roots(1,c)],[pt(x) for x,_,_ in roots(c,c)]

def gap(a,par,d,C,first=False):
    s,r,l,w,q,A,B=par
    v=l+I(Q//2)
    firstdual,ms,c,rs,rt=propose(par,a.mid(),d,first)
    check((q+d*c).l>0 and (q+d*c).u<C.l)
    def rootbounds(x,y,U0,initial):
        out=[]
        for i,(t,S,E,U) in enumerate([(l,-A,w,U0[0]),(v,B,w*s,U0[1])]):
            if not i and initial and first:
                out.append(l/q)
                continue
            z=t+d*U
            val=U*(S+d*U*E*tail(a*d*U))+(1-z)*x+r*z*y
            sl=S+d*(r*y-x)+E*d*U*series(a*d*U,1)
            sign=1 if i else -1
            check((sign*sl).l>0)
            rad=(sym(val)/(sign*sl)).u
            for _ in range(12):
                W=I(-rad,rad)
                worst=(sign*sl).l-(sym(d)*W).u
                if worst>0 and val.radius()*Q<rad*worst:break
                rad=rad*11//10+3
            else:raise ArithmeticError('root')
            z=t+d*(U+W)
            check(z.l>0 and z.u<Q)
            out.append(U+W)
        check((l+d*out[0]).u<(v+d*out[1]).l)
        return out
    one=I(Q)
    head=rootbounds(one,c,rs,True)
    body=rootbounds(c,c,rt,False)
    if first:firstdual[0]=l/q
    u,z=firstdual
    ms[0]=u*(2*l+d*u)-z*(2*v+d*z)
    # Redundant join guard. Check the necessary interval identity via
    # width times sum of endpoints. The exact identities are in Join89.lean.
    def join(U,V,m):
        residual=(U-V)*(l+v+d*(U+V))-(U+V)/2-m
        check(residual.l<=0<=residual.u)
    join(u,z,ms[0])
    def bill(R,D,x,y,initial):
        ans=I(0)
        for i,(t,S,E) in enumerate([(l,-A,w),(v,B,w*s)]):
            if not i and initial and first:continue
            U=R[i];V=D[i]
            z=t+d*V
            check(z.l>=0 and z.u<=Q)
            p=d*U; b=d*V
            h=I(min(p.l,b.l),max(p.u,b.u))
            e=I(0,(h*h).u)
            slope=S+d*(r*y-x)+E*(2*p+b)/3-a*e/2
            ans+=I(slope.radius())*(U-V)*(U-V)
        check((l+d*D[0]).u<(v+d*D[1]).l)
        return ans
    price=bill(head,firstdual,one,c,True)
    power=r
    ms.append(I(0))
    for left,right in zip(ms,ms[1:]):
        b=right-left
        h=((l+v)*b/2-right)/(1-d*b)
        join(h+b/4,h-b/4,right)
        price+=power*bill(body,(h+b/4,h-b/4),c,c,False)
        power=power*r
    last=bill(body,(I(0),I(0)),c,c,False)
    return a*price+power*last/series(a,1)

# Each bound applies to the scaled price, 9^n times the relative excess.
def target(n):
    return 480 if n==1 else 290 if n<=13 else 186 if n<=30 else 156 if n<=45 else 131

def verify(lo,hi,debug=False):
    es,mu,C=box(lo,hi)
    par=bounds(lo,hi); a=I(lo,hi)
    s,r,l,w,q,A,B=par
    _,J,H=edge(hi)
    risk=I(lo)*J+r*H/series(a,1)
    check(risk.l>0)
    def test(d,U,first=False,depth=0):
        try:
            z=gap(a,par,d,C,first)
            if z.u*1000*U[0]<risk.l*U[1]:return 1
        except (ArithmeticError,OverflowError,ValueError):pass
        if first or depth>9:
            if debug:print('failed',d,first,U[0]/U[1],locals().get('z'),risk,depth)
            raise ArithmeticError('gap')
        m=(d.l+d.u)//2
        # In a single-site test include the reduction in squared amplitude.
        def sub(h):
            F=(U[0]*h.radius()**2,U[1]*d.radius()**2) if len(U)==2 else U
            return test(h,F,False,depth+1)
        return sub(I(d.l,m))+sub(I(m,d.u))
    # list of rational weights, true amplitude and physical factors
    units=[]
    for i in range(59):
        n=i+1
        u=max(i-len(es)+1,0)
        D=es[min(i,len(es)-1)].radius()
        num=9*(9*r.u)**i*D*D*mu.u**(2*u)
        den=target(n)*Q**(i+2+2*u)
        units.append((num,den))
    count=0
    # At high rates use the true height at n, repeated. Parity monotonicity.
    for n in range(1,60):
        if lo<18*Q//10:break
        if n+1>=len(es):break
        if (9*r.u)**n*r.u*(es[n].radius()+es[n+1].radius())*1000 < target(n)*Q**n*series(a,1).l*risk.l:
            units[n-1]=None
    for i in range(3):
        if units[i] is None:continue
        d=es[i] if not i else I(min(0,es[i].l),max(0,es[i].u))
        count+=test(d,units[i],not i)
    def group(start,stop):
        S=[u for u in units[start:stop] if u]
        if not S:return 0
        V=max(S,key=lambda t:t[0]/t[1])
        check(all(x*V[1]<=y*V[0] for x,y in S))
        D=max(es[min(i,len(es)-1)].radius() for i in range(start,stop) if units[i])
        return test(I(-D,D),V+(1,))
    count+=group(3,6)
    count+=group(6,59)
    return count

def cover(lo,hi):
    try:
        n=verify(lo,hi)
        return 1,n
    except ArithmeticError:
        if hi-lo<Q//50000:
            print('failure',lo,hi,flush=True)
            verify(lo,hi,True)
            raise
        m=(lo+hi)//2
        a,b=cover(lo,m)
        c,d=cover(m,hi)
        return (a+c,b+d)
def part(i):
    return cover(i*Q//100,(i+1)*Q//100 if i!=259 else (260*Q+99)//100)
if __name__=='__main__':
    import concurrent.futures
    with concurrent.futures.ProcessPoolExecutor(5) as pool:
        out=list(pool.map(part,range(260)))
    print('PASS rate intervals',sum(x for x,y in out),'suffix intervals',sum(y for x,y in out))
    print('PASS all 59 short prefixes, including the joint zero-rate endpoint')
