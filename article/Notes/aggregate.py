"""Accelerated finite certificate. All units as in sparsedual.py.
A bounded numerical implementation. Reject on failed proof tests.
"""
from fractions import Fraction as Q
from sparsedual import arb,ctx,check,cells,ball,exact,pos,roots,primitive,integral,verify

def solve(poles,k,b,n,C,T,L,bits=144,sweeps=21,adaptive=False):
    """T aggregate iterations. L is the initial positive model curvature.
    Select adaptive=True to backtrack on observed error. The work budget
    may expire without proof. Returns a witness, direct report and model bounds.
    """
    old=ctx.prec
    try:
        rows=sorted(C);C=set(C)
        check(type(T) is int and T>=1 and n>=3 and (not b or b%2)
              and (n+b)%2 and b<k<b+n and k-b in C and
              all(0<i<n and (i+b)%2==0 for i in C) and len(C)==len(rows)
              and type(bits) is int and bits>=96 and sweeps>0,'parameters')
        ctx.prec=bits
        poles=list(poles);K,p,m,M,theta=cells(poles,b,n,k)
        W=sum(m[:-1])/2
        first=int(not b)
        free=range(first,n)
        th=exact(theta.mid())
        check(0<th<=Q(1,2),'theta approximation')
        mass=[exact(v.mid()) for v in M]
        scale=1<<(bits//2)
        def dyadic(v):return Q(round(v*scale),scale)
        def zero():return [Q(0)]*(n+1)
        def signed(row,x,z):
            arc=roots(row,x,z,bits//3)
            if arc is None:return Q(0),Q(0)
            a,d=arc
            lo=max(Q(0),dyadic(exact(a.mid())))
            hi=min(Q(1),dyadic(exact(d.mid())))
            check(lo<=hi,'arc order')
            return lo,hi
        def errors(row,x,z,l,r):
            arc=roots(row,x,z,bits//3)
            fun=lambda s:primitive(row,x,z,s)
            if arc is None:
                loss=integral(row,x,z,arb(2)**(-bits//3))[0]-fun(arb(1))
            else:loss=2*(fun(arc[0])-fun(arc[1]))
            return pos(loss+2*(fun(ball(r))-fun(ball(l))))
        def linear(v,j):return 2*v[j]-v[j-1]-v[j+1]
        A=Q(0);y=zero();z=zero();ps=zero();qs=zero()
        L=Q(L);check(L>0,'model curvature')
        logs=[];total=arb(0)
        for i in range(1,T+1):
            if adaptive:L/=2
            for count in range(24):
                # A >= L*a^2 is automatic with a=i/(2L) at fixed L.
                # Backtracking instead uses the exact model test below.
                a=Q(i,2)/L;B=A+a
                x=[ball((A*s+a*t)/B) for s,t in zip(y,z)]
                P=ps[:];R=qs[:];arcs=[]
                for j in range(n):
                    l,r=signed(K(j),x[j],x[j+1])
                    arcs.append((l,r))
                    P[j]+=a*(1-(r-l)*(2-l-r))
                    R[j]+=a*(1-(r-l)*(r+l))
                v=zero()
                for j in free:v[j]=B-P[j]-(R[j-1] if j else B*th)
                u=zero()
                for _ in range(sweeps):
                    un=zero()
                    for j in rows:
                        d=6-int(j==n-1)
                        nbr=(u[j-2] if j>=2 else 0)+(u[j+2] if j+2<n else 0)
                        val=(-(mass[j]+linear(v,j))/B-nbr)/d
                        un[j]=min(Q(1,2),max(Q(0),dyadic(val)))
                    if un==u:break
                    u=un
                for j in free:
                    v[j]+=B*(2*u[j]-(u[j-1] if j else 0)-u[j+1])
                y1=[(A*s+a*t)/B for s,t in zip(y,v)]
                yy=list(map(ball,y1))
                smooth=sum(errors(K(j),yy[j],yy[j+1],balll,ballr)
                           for j,(balll,ballr) in enumerate(arcs))
                hinge=arb(0)
                for j in rows:
                    tap=M[j]+ball(linear(v,j))
                    hinge+=ball(u[j])*pos(tap)+ball(Q(1,2)-u[j])*pos(-tap)
                charge=ball(B)*(smooth+hinge)-ball(sum((v[j]-z[j])**2 for j in free)/2)
                if not adaptive or charge<ball(Q(1,T**2)):break
                L*=2
            else:raise ValueError('backtracking budget')
            total+=pos(charge)
            logs.append(count+1)
            y,z,ps,qs,A=y1,v,P,R,B
        # The last multiplier belongs to the aggregate model. Do not average
        # the individual proximal multipliers.
        delta=max(abs(-ball(z[j]/A)+(theta-ball(th) if j==0 else 0)).upper() for j in free)
        odds=Q(5,4)*(exact(delta)+Q(1,scale))/exact(theta.lower())
        lam=odds/(1+odds)
        w=dict(start=b,kept=rows,heights=y,dual=[u[j] for j in rows],
               right=[z0/A for z0 in qs[:-1]],mix=lam)
        if not b:w['first']=ps[0]/A
        norm2=sum(z[j]**2 for j in free)
        repair=W*(2*(1-theta)*ball(lam)+ball(Q(5,2)*(1-lam))*delta)
        cert=total/ball(A)-ball(norm2/(2*A))+repair+abs(theta-ball(th))*abs(ball(y[0]))
        cap=exact(cert.upper())+Q(1,scale)
        check(cap>0,'model cap')
        rep=verify(poles,k,w,bits=2*bits,steps=bits,gap_tol=cap)
        return w,rep,dict(cap=ball(cap).str(9),trials=sum(logs),weight=ball(A).str(8),
                          support=total.str(8),repair=repair.str(8))
    finally:ctx.prec=old
