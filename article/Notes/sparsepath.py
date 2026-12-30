"""Sparse proposals for the finite zero-terminal problem.
The exact dyadic path search is sufficient only. Validate with sparsedual.verify.
"""
from fractions import Fraction as Q
from math import isqrt
from sparsedual import arb,ctx,check,cells,ball,exact,pos,roots,primitive,integral,verify

def path(boxes,multipliers,theta=None,bits=96):
    """boxes[j]=((p_low,p_high),(q_low,q_high)), exact Fraction pairs.
    multipliers has n+1 entries with zeros at the ends.
    theta=None is a fixed origin. θ is rational when supplied here.
    """
    n=len(boxes);u=list(map(Q,multipliers))
    check(n>0 and len(u)==n+1 and u[0]==u[-1]==0 and
          all(0<=a<=Q(1,2) for a in u),'multipliers')
    def meet(I,J):
        a=max(Q(0),Q(I[0]),Q(J[0]));b=min(Q(1),Q(I[1]),Q(J[1]))
        check(a<=b,'empty inner approximation')
        return a,b
    def down(x):
        return Q(isqrt((x.numerator<<(2*bits))//x.denominator),1<<bits)
    def reach(I):
        l,r=I
        return 2-l-2*down(1-l),2*down(r)-r
    def mid(I):return (I[0]+I[1])/2
    P=[];B=[]
    for j,(a,b) in enumerate(boxes):
        if j:
            v=1+2*u[j]-u[j-1]-u[j+1]
            a=meet(a,(v-B[-1][1],v-B[-1][0]))
        else:
            a=meet(a,(0,1) if theta is None else (1-Q(theta)-u[1],)*2)
        P.append(a);B.append(meet(b,reach(a)))
    p=[None]*n;q=p[:];q[-1]=mid(B[-1])
    for j in reversed(range(n)):
        p[j]=mid(meet(P[j],reach((q[j],q[j]))))
        check((p[j]+q[j])**2<=4*min(p[j],q[j]),'lens')
        if j:
            q[j-1]=1+2*u[j]-u[j-1]-u[j+1]-p[j]
            check(B[j-1][0]<=q[j-1]<=B[j-1][1],'backtrack')
    return p,q

def averaged(poles,k,b,n,C,sweeps,bits=144):
    """Bounded reference experiment. Reject if local support errors are too large.
    Uses sweeps^2 iterations, step R/(2*sweeps), linear storage and dyadic data.
    """
    old=ctx.prec
    try:
        check(type(sweeps) is int and sweeps>=1 and n>=3 and (not b or b%2)
              and (n+b)%2 and b<k<b+n and k-b in C and
              all(0<i<n and (i+b)%2==0 for i in C) and len(C)==len(set(C)),'record')
        ctx.prec=bits
        poles=list(poles);K,p,m,M,theta=cells(poles,b,n,k)
        d=n-int(not b);N=sweeps**2
        area=sum(m[:-1])/2
        R=exact((12*area/theta).upper())
        s=R/(2*sweeps);theta0=exact(theta.mid())
        check(0<theta0<=Q(1,2) and abs(theta-ball(theta0))<ball(Q(1,8*sweeps)),'start precision')
        y=[Q(0)]*(n+1);ys=y[:];us=y[:]
        ps=y[:-1];qs=y[:-1]
        for _ in range(N):
            x=list(map(ball,y))
            l=[];r=[];u=[Q(0)]*(n+1)
            loss=arb(0)
            for j in range(n):
                row=K(j);a,z=x[j:j+2]
                it=roots(row,a,z,bits//3)
                if it is None:
                    v,A,B=integral(row,a,z,arb(2)**(-bits//3))
                    l.append(Q(1));r.append(Q(1))
                    loss+=pos(v-primitive(row,a,z,arb(1)))
                else:
                    a0,b0=it
                    lo=max(Q(0),exact(a0.mid()));hi=min(Q(1),exact(b0.mid()))
                    check(lo<=hi,'root bracket')
                    l.append(1-(hi-lo)*(2-hi-lo));r.append(1-(hi-lo)*(hi+lo))
                    val=lambda t:primitive(row,a,z,t)
                    loss+=pos(2*(val(a0)-val(b0)+val(ball(hi))-val(ball(lo))))
                ps[j]+=l[-1];qs[j]+=r[-1]
            for j in C:
                tap=M[j]+2*x[j]-x[j-1]-x[j+1]
                if tap.mid()<0:u[j]=Q(1,2)
                loss+=pos(tap if u[j] else -tap)/2
                us[j]+=u[j]
            check(loss<ball(d*R/sweeps),'insufficient accuracy in averaging proposal')
            for j in range(int(not b),n):
                g=l[j]+(r[j-1] if j else theta0)-1-2*u[j]+u[j+1]+(u[j-1] if j else 0)
                ys[j]+=y[j]
                y[j]=min(R,max(-R,y[j]-s*g))
        U=[v/N for v in us];P=[v/N for v in ps];B=[v/N for v in qs]
        residual=[abs(ball(P[j]-1-2*U[j]+U[j+1]+(U[j-1] if j else 0))+
                      (ball(B[j-1]) if j else theta)) for j in range(int(not b),n)]
        delta=max(exact(z.upper()) for z in residual)
        # A positive extra allowance gives strict lens margins.
        h=4*(delta+Q(1,1<<bits//2))/exact(theta.lower())
        box=dict(start=b,kept=list(C),heights=[x/N for x in ys],dual=[U[j] for j in sorted(C)],
                 right=B,mix=h/(1+h))
        if not b:box.update(first=P[0])
        result=verify(poles,k,box,bits=bits*2,steps=bits,gap_tol=4*d*R/sweeps)
        return box,result
    finally:ctx.prec=old
