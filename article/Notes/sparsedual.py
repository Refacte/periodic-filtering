"""Independent linear-storage dual verifier. Exact strings or rationals.
The finite mode certifies the zero-terminal problem. Half-line mode also
requires the moment screen, a valid start and a certified right allowance.
"""
from locate import arb,ctx,check,terms,parse,rational
from cuts import ball,integral,exact
from gap import prepare
from fractions import Fraction as Q

def pos(v):return v.max(arb(0))
def roots(row,x,y,steps):
    def ev(v):
        return x*(1-v)+y*v+sum(c*((-t*v).expm1()-v*q) for t,c,q in row)
    if x<=0 and y<=0:return arb(0),arb(1)
    a=arb(0);b=arb(1)
    for _ in range(steps):
        c=(a+b)/2
        if ev(c)<0:break
        slope=y-x-sum(C*(t*(-t*c).exp()+q) for t,C,q in row)
        if slope<0:a=c
        elif slope>0:b=c
        else:return None
    else:return None
    def length(reverse,B):
        if B<=0:return arb(0)
        lo=arb(0);hi=1-c if reverse else c
        for _ in range(steps):
            t=(lo+hi)/2
            v=ev(1-t if reverse else t)
            if v>0:lo=t
            elif v<0:hi=t
            else:break
        return lo.union(hi)
    return length(False,x),1-length(True,y)

def primitive(row,x,y,v):
    return x*v+(y-x)*v*v/2+sum(c*(-(-t*v).expm1()/t-v-q*v*v/2) for t,c,q in row)

def lens(a,b):
    """Require a certified moment pair. Clipped equalities may need more precision."""
    if a==1 and b==1:return arb(0),arb(0)
    s=(a+b)**2
    check(a>=0 and b>=0 and a<=1 and b<=1 and s<=4*a and s<=4*b,'moment inequalities')
    w=1-(a+b)/2
    check(w>0,'interval width')
    c=(1-b)/(2*w)
    return c-w/2,c+w/2

def cells(poles,b,n,anchor):
    # One row at a time. Unit is the first pole at the absolute anchor.
    rows=terms(parse(poles))
    unit=rows[0][1]*(-rows[0][0]*anchor).exp()
    check(unit.is_finite() and unit>0,'unit')
    def at(j):
        return [(t,a*(-t*(b+j)).exp()/unit,c*(-t*(b+j)).exp()/unit) for t,a,c in rows]
    def kernel(j):
        return [(t,a/t**2,(-t).expm1()) for t,a,c in at(j)]
    p=[];m=[];M=[arb(0)]
    for j in range(n+1):
        v=at(j)
        p.append(sum(a for t,a,c in v));m.append(sum(c for t,a,c in v))
        if j:M.append(m[j-1]+sum(a*(t+(-t).expm1())/t**2 for t,a,c in v))
    theta=2*m[0]/sum(c for _,_,c in at(-1)) if b else ball('.5')
    check(theta>0 and theta<=ball('.5'),'incoming')
    return kernel,p,m,M,theta

def tail_metric(l,r,p0,p1,E):
    """Lower diagonal and upper cross bounds along every affine interpolation
    with endpoint displacements at most E. Failure leaves the tilt test intact.
    """
    if not (p1>0 and r>l):return None
    eta=(4*E/(p1*(r-l))).upper()
    if not (l>eta and r+eta<1 and r-l>2*eta):return None
    a=l+arb(0,eta);z=r+arb(0,eta)
    if not (a>0 and z<1 and z>a):return None
    dL=(4*((1-a)**2+(1-z)**2)/(p0*(z-a))).lower()
    dR=(4*(a*a+z*z)/(p0*(z-a))).lower()
    c=(4*(a*(1-a)+z*(1-z))/(p1*(z-a))).upper()
    if dL>0 and dR>0 and c>0 and c.is_finite():return dL,dR,c
    return None

def tail_eliminate(cur,nxt,E,aff,res,obstacle=0):
    """At cell j, E bounds delta[j+1]. Input aff bounds delta[j+2]
    by f*delta[j+1]+g. Output aff moves this relation one knot left.
    """
    if cur and nxt:
        f,g=aff
        den=(cur[1]+nxt[0]-nxt[2]*f).lower()
        if den>0:
            F=(cur[2]/den).upper()
            G=((res+nxt[2]*g)/den).upper()
            safe=(1-4*F/5).lower()
            if safe>0 and G.is_finite():
                E=E.min((G/safe).max(F*obstacle+G).upper()).upper()
                return E,(F,G)
    return E,(arb(0),E)

def prefix_flux(poles,k,first,box,terminal,steps):
    """Enclose the output at one fixed terminal. All interior taps
    are checked slack or feasible, with zero multipliers at this probe.
    """
    from soft import signs
    pairs=box['pairs']
    check(type(pairs) is int and pairs>=1 and first==k-1 and len(box['bounds'])==2*pairs,'probe dimensions')
    n=2*pairs;start=first-n;i=start-1
    check(i>=2,'probe start')
    rows,q,quick,screen=prepare(poles)
    check(2400*q(start)<=1,'probe ratio')
    a=((5*q(i))**2).upper()
    left=sum(A*(-t*(i-a)).exp() for t,A,c in rows)
    moment=sum(c*(-t*i).exp() for t,A,c in rows)
    check(a<1 and 20*a*left<=moment,'probe lower input')
    K,p,m,M,theta=cells(poles,start,n,k)
    bounds=[tuple(map(ball,row)) for row in box['bounds']]
    check(all(l.is_finite() and u.is_finite() and l<u for l,u in bounds),'probe box')
    for flip in (0,1):
        y=[z[(j+flip)%2] for j,z in enumerate(bounds)]+[terminal]
        prev=(3 if not flip else ball('1.5'))*q(i)-ball('.5')
        for j in range(n):
            A,B=signs(K(j),y[j],y[j+1],steps)
            check((-1)**(j+flip)*(prev+A)<0,('probe face',j,flip))
            prev=B
    l=[z[0] for z in bounds]+[terminal];u=[z[1] for z in bounds]+[terminal]
    for j in range(1,n,2):
        check(M[j]+2*l[j]-u[j-1]-u[j+1]>=0,('probe tap',j))
    z=K(n-1)
    lower=signs(z,l[-2],terminal,steps)[1]+ball('.5')
    upper=signs(z,u[-2],terminal,steps)[1]+ball('.5')
    interval=lower.union(upper)
    check(interval>0 and interval<=ball('.5'),'probe flux')
    return interval.mid(),interval.rad().upper()

def verify(poles,k,w,bits=400,steps=160,physical=False,tol=None,gap_tol=None,*,accelerated=False,robust=False):
    """An interval report. If tol is supplied, require strict absolute accuracy.
    dual_gap is the local defect sum. In physical mode include boundary charges."""
    old=ctx.prec
    try:
        check(type(bits) is int and bits>=64 and type(steps) is int and steps>0,'precision')
        ctx.prec=bits
        poles=list(poles)
        b=w['start'];y=list(map(ball,w['heights']));n=len(y)-1
        check(all(type(i) is int for i in (k,b)) and n>=3 and 0<=b<k<b+n and
              k%2==0 and (b==0 or b%2==1) and (b+n)%2==1,'window')
        t=k-b
        check((b or y[0]==0) and (physical or y[n]==0) and all(v.is_finite() for v in y),'endpoints')
        K,p,m,M,theta=cells(poles,b,n,k)
        C=set(w['kept'])
        check(t in C and len(C)==len(w['kept']) and
              all(type(i) is int and 0<i<n and (i+b)%2==0 for i in C),'kept')
        pairs=w.get("pairs",0);a=2*pairs
        check(type(pairs) is int and 0<=a<t and (not a or (physical and b)),"interface")
        if "probe" in w:check(physical and b==k-1 and not pairs,"probe mode")
        left=uncertainty=arb(0)
        if physical:
            _,q,quick,sc=prepare(poles)
            check(all(i-b in C for i in sc['retained'] if b<i<b+n),'coverage')
            if "probe" in w:
                check(quick(b),"physical input")
                theta,uncertainty=prefix_flux(poles,k,b,w["probe"],y[0],steps)
                left=uncertainty*abs(y[0]).max(abs(y[0]-2*m[0]))
            elif a:
                check(2400*q(b+a)<=1 and set(range(1,a,2))<=C,'prefix')
                uncertainty=3*q(b+a-1)*ball('3/5')**pairs
                left=uncertainty*abs(y[a]).max(abs(y[a]-2*m[a]))
            elif b:
                check(quick(b),'physical input')
                cap=(3 if q(b)*2400<=1 else (6 if b>=3 and q(b-2)*2400<=1 else 12))*q(b-1)
                uncertainty=abs(theta).max(abs(cap-theta))
                left=uncertainty*abs(y[0]).max(abs(y[0]-2*m[0]))
        arcs=[];P=[];Qm=[];base=[]
        for j in range(n):
            row=K(j);x,z=y[j:j+2]
            arc=roots(row,x,z,steps)
            arcs.append(arc)
            if arc is None:
                val,A,B=integral(row,x,z,arb(2)**(-steps))
                P.append(A+ball('.5'));Qm.append(B+ball('.5'))
                base.append(val-primitive(row,x,z,arb(1)))
            else:
                l,r=arc
                P.append(1-(r-l)*(2-l-r));Qm.append(1-(r-l)*(l+r))
                base.append(2*(primitive(row,x,z,l)-primitive(row,x,z,r)))
        # Multipliers and right moments can be supplied. The left moments
        # are recovered by the exact balance identities, never by a tolerance.
        U=[arb(0)]*(n+1)
        for i in C:U[i]=pos((Qm[i-1]+P[i]-1)/2).min(ball('.5'))
        if 'dual' in w:
            u=w['dual']
            check(len(u)==len(C),'multiplier count')
            for i,v in zip(sorted(C),u):
                U[i]=ball(v)
                check(U[i]>=0 and U[i]<=ball('.5'),'multiplier')
        right=list(map(ball,w['right'])) if 'right' in w else Qm
        check(len(right)==n,'edge count')
        A0=ball(w['first']) if 'first' in w else P[0]
        check(b==0 or 'first' not in w,'free start')
        # For a monotone probe we can match the first equation exactly.
        # Any positive theta <= 1/2 works if we pay for the new discrepancy.
        if "probe" in w and w.get("align",True):
            target=1-U[1]-P[0]
            if target>0 and target<=ball('.5'):
                uncertainty=(uncertainty+abs(theta-target)).upper()
                theta=target
                left=uncertainty*abs(y[0]).max(abs(y[0]-2*m[0]))
        def balanced(B,u,first):
            return [1-theta-u[1] if b else first]+[
                1+2*u[j]-u[j-1]-u[j+1]-B[j-1] for j in range(1,n)]
        aa=balanced(right,U,A0)
        residual=max([abs(a-x).upper().max(abs(v-z).upper()) for a,x,v,z in zip(aa,P,right,Qm)],
                     key=lambda v:v.mid())
        # Move toward strict alternating moments. Test all inequalities
        # afresh, including when given externally chosen dual coordinates.
        def build(lam):
            keep=1-lam
            B=[keep*z+lam*(theta if j%2 else 1-theta) for j,z in enumerate(right)]
            u=[keep*z for z in U]
            A=balanced(B,u,keep*A0+lam*ball('.5'))
            return A,B,u,[lens(x,z) for x,z in zip(A,B)]
        if 'mix' in w:
            mix=ball(w['mix']);check(mix>=0 and mix<=1,'mix')
            A,B,u,dual=build(mix)
        else:
            try:
                mix=arb(0);A,B,u,dual=build(mix)
            except ValueError:
                h=8*residual/theta+arb(2)**(-bits//2)
                mix=(h/(1+h)).upper()
                if not mix<1:mix=arb(1)
                A,B,u,dual=build(mix)
        # Optional independent even tap projection, keeping the same dual.
        if w.get('project',False):
            for i in C:
                y[i]=y[i].max((y[i-1]+y[i+1]-M[i])/2)
            for j in range(n):
                row=K(j);x,z=y[j:j+2]
                arc=roots(row,x,z,steps);arcs[j]=arc
                if arc is None:
                    v,f,g=integral(row,x,z,arb(2)**(-steps))
                    P[j]=f+ball('.5');Qm[j]=g+ball('.5')
                    base[j]=v-primitive(row,x,z,arb(1))
                else:
                    l,r=arc
                    P[j]=1-(r-l)*(2-l-r);Qm[j]=1-(r-l)*(l+r)
                    base[j]=2*(primitive(row,x,z,l)-primitive(row,x,z,r))
        budget=arb(0);bad=0
        for j,(l,r) in enumerate(dual):
            row=K(j);x,z=y[j:j+2]
            budget+=pos(base[j]+2*(primitive(row,x,z,r)-primitive(row,x,z,l)))
        for i in C:
            slack=M[i]+2*y[i]-y[i-1]-y[i+1]
            budget+=u[i]*pos(slack)+(ball('.5')-u[i])*pos(-slack)
            bad+=int(bool(slack<0))
        check(budget.is_finite(),'nonfinite gap')
        gap=budget.upper()
        if gap_tol is not None:
            check(not physical and gap<ball(gap_tol),'finite gap')
        sharp=((arb(2).root(3)-1)/2).sqrt()
        tail=arb(0);cut=None
        if physical:
            # The odd terminal may move. Include a possible last multiplier.
            def W(i):
                if accelerated and i>=4 and p[i]>ball('.98')*p[i-4]:
                    return abs(y[i]).max(abs(y[i]-ball('.16')*p[i]))
                return abs(y[i]+m[i-1]).max(abs(y[i]-2*m[i]))
            tail=ball('1.5')*W(n)
            move=arb(0);Z=W(n)
            if accelerated:
                E=Z.upper();nxt=None;aff=(arb(0),E)
            if robust:
                Ubound=Z.upper();after=None;line=(arb(0),Ubound)
            for j in range(n-1,max(C),-1):
                if arcs[j] is None:break
                l,r=arcs[j]
                if not (l>=ball('.24') and l<=ball('.26') and r>=ball('.74') and
                        r<=ball('.76') and p[j+1]>=ball('.98')*p[j]):break
                move=move.max(W(j)*abs(A[j]-P[j]))
                Z=Z*4/5
                z=move+Z*(40*Z/(p[j+1]*(r-l))).min(arb(1))
                if accelerated:
                    cur=tail_metric(l,r,p[j],p[j+1],E)
                    res=abs(Qm[j]+P[j+1]-1).upper() if nxt else arb(0)
                    E,aff=tail_eliminate(cur,nxt,E,aff,res)
                    trial=move+(4*E/5)*(32*E/(p[j+1]*(r-l))).min(arb(1))
                    if trial.upper()<z.upper():z=trial
                    E=(4*E/5).upper();nxt=cur
                if robust:
                    # A second, independent conditional induction with no T_h.
                    # The quantitative tilt gives delta[j] <= max(4*delta[j+1]/5,obs).
                    err=abs(A[j]-P[j]).upper()
                    obs=W(j).upper()
                    if err*128<1:obs=obs.min((16*p[j]*err).upper()).upper()
                    here=tail_metric(l,r,p[j],p[j+1],Ubound.max(obs))
                    res=abs(Qm[j]+P[j+1]-1).upper() if after else arb(0)
                    Ubound,line=tail_eliminate(here,after,Ubound,line,res,obs)
                    reduced=(4*Ubound/5).max(obs).upper()
                    trial=reduced*(err+(32*Ubound.max(reduced)/(p[j+1]*(r-l))).min(arb(1)))
                    if trial.upper()<z.upper():z=trial
                    Ubound=reduced;after=here
                if z.upper()<tail.upper():cut=b+j;tail=z
        H=gap+left.upper()+tail.upper()
        # The first height uncertainty feeds back into the same energy.
        if physical and b:
            size=n if cut is None else cut-b
            for _ in range(12 if accelerated else 6):
                V=W(size)
                for j in reversed(range(a,size)):
                    if j==t:bound2=V
                    if j==t-1:bound1=V
                    far=V
                    V=W(j) if j>a else abs(y[a]).max(abs(y[a]-2*m[a]))
                    if not arcs[j]:continue
                    l,r=arcs[j]
                    if not r>l:continue
                    mu=((H/(p[j+1]*(r-l))).sqrt()/sharp).upper()
                    if not r-l>2*mu:continue
                    def slope(c):
                        def f(a):
                            return y[j+1]-y[j]-sum(C*(v*(-v*a).exp()+q) for v,C,q in K(j))
                        return abs(f(c-mu)).max(abs(f(c+mu)))
                    if l>mu and 1-r>mu:
                        V=V.min(mu*((r+mu)*slope(l)+(l+mu)*slope(r))/(r-l-2*mu))
                    for c in (l,r):
                        if c>mu and 1-c>mu:
                            V=V.min((mu*slope(c)+(c+mu)*far)/(1-c-mu))
                if robust and t==a+1 and u[t]>4*(H/p[t+1]).root(3):
                    V=V.min(2*bound1+bound2+abs(M[t]+2*y[t]-y[t-1]-y[t+1]))
                left=left.min(uncertainty*V)
                H=H.min(gap+left.upper()+tail.upper()).upper()
        pricefactor=arb(6).sqrt() if accelerated else 1/sharp
        radius=4*(H/p[t+1]).root(3)
        if arcs[t-1] and arcs[t]:
            def inv(j):
                l,r=arcs[j];check(r>l,'negative length')
                return 1/(p[j+1]*(r-l))
            radius=radius.min((H*(inv(t-1)+inv(t))).sqrt()*pricefactor)
        # Simultaneous enclosure for the dual multiplier at the target.
        dualrad=4*(H/p[t+1]).root(3)
        gs=[]
        for j in [t-1,t]:
            a,z=dual[j];g=z-a-(16*H/p[j+1]).root(3)
            if g>0:gs.append(1/(p[j+1]*g))
        if len(gs)==2:dualrad=dualrad.min((H*sum(gs)).sqrt()*pricefactor)
        second=u[t]+arb(0,dualrad.upper())
        estimate=pos((Qm[t-1]+P[t]-1)/2)
        out=estimate+arb(0,radius.upper())
        check(out.overlaps(second),'incompatible prices')
        out=out.intersection(second)
        check(out.is_finite(),'depth')
        mid=out.mid().str(max(20,bits//4),radius=False)
        err=abs(out-ball(mid)).upper()
        if tol is not None:check(err<ball(tol),('absolute error',err.str(8)))
        return dict(index=k,cells=n+2*w.get('probe',{}).get('pairs',0),scope='half-line' if physical else 'finite',depth=mid,
                    radius=err.str(10),positive=bool(out>0),cut=cut,dual_gap=gap.str(9),
                    negative_slacks=bad,mix=mix.str(6),left=left.upper().str(6),tail=tail.upper().str(7))
    finally:ctx.prec=old
