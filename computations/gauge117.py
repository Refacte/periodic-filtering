"""Alternate direct physical jet test for Theorem 150, run in edition root.
Use python-flint 0.9.0 and assertions. See Gauge117.md for derivations.
"""
import cycle104 as cy
from flint import arb as B, arb_series as S, ctx, acb as Z
from math import factorial,prod
from pathlib import Path
import json
if not __debug__:raise RuntimeError('enable assertions')

def drop(p,n):
    cy.vanishes(p,n)
    return S(p.coeffs()[n:],prec=p.prec-n)

def trim(p,n):
    assert p.prec>=n
    return S(p.coeffs()[:n])

def solve(N=322,dps=850):
    # Direct coordinate X=Z/R=t^2. No u composition or Lagrange inversion.
    c,p,R=cy.roots(dps)
    assert R>B('.202895118378028313')
    ctx.cap=N+3
    x=S([0,1])
    r=cy.zeta(c+x)
    assert r[0].contains(0)
    r[0]=0
    a=c+r.reversion()(R*x)
    cy.vanishes(cy.zeta(a)-R*x,N+3)
    ctx.cap=2*N+6
    t=S([0,1])
    # Explicit lift instead of depending on the composed series precision.
    a2=S([a[i//2] if i%2==0 else B(0) for i in range(2*N+6)])
    d0=S([c.tanh()])
    f,g,k=cy.cycle(a2,t,d0),cy.cycle(a2,t,d0+t*t),cy.cycle(a2,2*t,d0)
    p,q=(k[2]-f[2])/3,g[2]-f[2]
    y,h=(k[3]/2-f[3])/3,g[3]-f[3]
    L=p*h-q*y
    A=S([((q*(f[3]-y)-h*(f[2]-p))/L).sqrt()])
    D=S([(y*(f[2]-p)-p*(f[3]-y))/L])
    assert A[0]>0
    m=1
    while m<N+1:
        n=min(2*m,N+1)
        ctx.cap=2*n+2
        t=S([0,1])
        w=t*trim(A,2*m)
        d=S([c.tanh()])+t*t*trim(D,2*m)
        a3=trim(a2,2*n+2)
        p=1+w
        r=(-4*a3).exp()
        e=(a3*p).exp()
        g,b=(e+1/e)/2,(e-1/e)/(2*p)
        z=(-a3*d/p).exp()
        def side(j):
            v=d/p+j
            h=g+v*b
            return z*h,z*(a3*p*b+v*(a3*g-b)/p+d*(a3*h-b)/p**2),z*(b-a3*h)/p
        l,lp,ld=side(-2)
        u,up,ud=side(2)
        H=l-r*cy.op(u)
        Y=lp+r*cy.op(up)
        J=ld-r*cy.op(ud)
        even=lambda v: (v+cy.op(v))/2
        odd=lambda v: (v-cy.op(v))/2
        f,g=drop(even(H),2),drop(odd(H),3)
        P,Q,U,V=drop(odd(Y),1),even(J),drop(even(Y),2),drop(odd(J),1)
        cy.vanishes(f,2*m)
        cy.vanishes(g,2*m)
        det=P*V-U*Q
        assert abs(det[0])>0
        a0=(Q*g-V*f)/det
        b0=(U*f-P*g)/det
        assert min(a0.prec,b0.prec)>=2*n-1
        A=S([A[i] if i<2*m else a0[i] if i%2==0 else B(0) for i in range(2*n)])
        D=S([D[i] if i<2*m else b0[i] if i%2==0 else B(0) for i in range(2*n)])
        m=n
    ctx.cap=2*N+4
    w=t*trim(A,2*(N+1))
    d=S([c.tanh()])+t*t*trim(D,2*(N+1))
    a3=trim(a2,ctx.cap)
    cy.vanishes(cy.cycle(a3,w,d),ctx.cap)
    M=cy.multiplier(a3,w,d)
    ln=drop(M.log(),2)
    z=R*t*t
    beta=-drop((1+z).log(),2)/ln
    assert beta.prec>=2*N+1 and beta[0].contains(B(1)/2)
    assert all(beta[i].contains(0) for i in range(1,2*N,2))
    ctx.cap=N+2
    return R,trim(a,N+2),S([beta[2*i] for i in range(N+1)],prec=N+1)

def raw(R,a,beta,N):
    x=S([0,R])
    z=-(1+x).sqrt()
    v=cy.rows(a,1,0,z)
    cy.vanishes(cy.det(v),N+2)
    A=-v[1]/v[0]
    e,r=a.exp(),(-4*a).exp()
    b=(e-1/e)/2
    c=(e-1/e)/(e+1/e)
    l,u=a*(1+A),a*(1-A)
    f1=(e*l-u/e)/2-A*b
    t=z*z
    p,q,y,h=cy.rows(a,1,0,t)
    E,P=e*l*l/2,u*u/(2*e)
    f2=(E-P)/2-A*f1
    rhs=(1-r*t)*((E+P)/2+(2+c)*f2-f1)-4*f2
    d=q*A
    det=p*h-q*y
    a2=(q*rhs-h*d)/det
    t2=(y*d-p*rhs)/det
    l2,u2=a*(t2+a2),a*(t2-a2)
    f2+=(e*l2-u2/e)/2-a2*b
    t=z*z*z
    p,q,y,h=cy.rows(a,1,0,t)
    E,P=e*l*(l2+l*l/6),u*(u2+u*u/6)/e
    f3=(E-P)/2-A*f2-a2*f1
    rhs=(1-r*t)*((E+P)/2+(2+c)*f3-f2-t2*f1)-4*f3
    d=q*(a2+A*t2)
    T=-R*(y*d-p*rhs)/drop(p*h-q*y,1)
    he=drop((1+x).log(),1)/R
    ell=(beta/(he*T)).sqrt()
    Q=(ell/ell[0]).log()+beta*he.log()
    assert T[0]>B('.20524') and T[0]<B('.20525')
    assert Q.prec>=N+1 and Q[0].contains(0)
    assert max(Q[i].rad() for i in range(N+1))<B('1e-70')
    print('PASS direct cycle and cubic, normalized gauge radii < 1e-70 through',N)
    assert all((Q[i]<0 if i in (1,3) else Q[i]>0) for i in range(1,N+1))
    assert all(Q[j]**2*j**3>Q[j-1]**2*(j-1)**3 for j in range(5,N+1))
    print('PASS gauge exceptions 1,3 and increasing positive normalization from 4 through',N)
    print('normalized 229', (Q[229]*229*B(229).sqrt()).str(25))
    return Q

def check(R,Q):
    import re
    ctx.prec=340
    D=226*227
    b=B('4503063780.4878928094','6e-11')
    A=2*B.pi()**2
    Rg=B('.202895118378028313')
    rows=[]
    J=[[B(z) for z in re.findall(r'\[[^\]]+\]',s)] for s in Path('multi115.log').read_text().splitlines() if s.startswith('J ')]
    assert len(J)==11
    for n in range(229,321):
        a,m=n-4,n-2
        k=A**(n-1)/(D*b*factorial(a))
        V=k*Q[n]/R**n
        G=k*B('.0485')/Rg**n/(n*B(n).sqrt())
        assert V>0 and G>0
        if n<=230:
            U=sum((-(-1)**j*l-(-1)**n*r)*A**j/prod(range(m+1-j,m+1)) for j,(l,r) in enumerate(J))/B.pi()
            T=-V-U*m*(m-1)/(b*D)
            center=B('-174.07552' if n==229 else '-93.88756')
            assert abs(T-center)<B('.00002')
            if n==229:
                assert -225*T>39166 and B('139.408447')<V<B('139.408448')
            else:assert B('59.627509')<V<B('59.627510')
            print('index',n,'gauge',V.str(18),'boundary',T.str(11))
        rows.append((a,V,G))
    # The tail uses Theorem 150's all-order upper bound reviewed separately.
    n=321
    t=B('.204')*A**320/(D*b*factorial(317)*Rg**321*n*B(n).sqrt())
    assert t<B('1e-36') and A/(317*Rg)<B(1)/3
    limits=[('154.19435','154.19436'),('203.84786','203.84788'),
            ('34728.18398','34728.18400'),('45911.31657','45911.31660')]
    for i,(low,high) in enumerate(limits):
        diff,rho=divmod(i,2)
        norm=(sum((a**diff*(v+rho*g))**2 for a,v,g in rows)+B(0,2*(317**diff*t)**2)).sqrt()
        assert B(low)<norm<B(high)
        print('PASS norm',i,norm.str(17))
    grids=json.loads(Path('gauge116-samples.json').read_text())
    N=2048
    for which,h,r in [('outer',0,1-B(2)**-15),('tuned',1,(B(41)/1000).root(N))]:
        assert len(grids[which])==N
        for j,(x,y) in enumerate(grids[which]):
            z=r*Z(0,2*B.pi()*j/N).exp()
            out=Z(0)
            for a,v,g in reversed(rows):
                out=z*out+v+h*g
            out=z**225*out+Z(B(0,3*t/2),B(0,3*t/2))
            saved=Z(B(x),B(y))
            assert saved.contains(out), (j,out.str(12),saved.str(12))
        print('PASS direct Horner included in all',N,which,'rectangles')

def disks():
    # Use the verified Wiener functions only in this part.
    import gauge116 as g
    R,x,b,l=g.source()
    t=g.cubic(x,-(l/2).exp())
    he=l.cut(2)/((2-g.s.u)*R)
    T0=t.p[0]+B(0,t.e)
    assert B('.20524846')<T0<B('.20524847')
    for radius in ['.001','.002','.01','.05']:
        eps=B(radius)
        u=1-(1-eps/R).sqrt()
        eta=g.s.scale**2
        assert 0<u<1<eta
        def bound(v):
            assert all(j%2==0 or y==0 for j,y in enumerate(v.p.coeffs()))
            return sum(abs(v.p[j])*(u/eta)**(j//2) for j in range(2,len(v.p),2))+v.e
        a,b1,c,d=map(bound,[x,b,t,he])
        ell0=(1/(2*T0)).sqrt()
        ellfactor=(2-(1-2*b1).sqrt())/((1-c/T0)*(1-d)).sqrt()
        # Bounds on Wiener norms are in epsilon, including the actual power of radius.
        ell=ell0*ellfactor
        delta=ell0*(ellfactor-1)
        sigma=2*b1/(eps*(1-d))
        if radius=='.001':
            assert u<B('.002467372') and a<B('.001230') and b1<B('.000943')
            assert c<B('.000326') and d<B('.000502')
            assert ell<B('1.564') and delta<B('.0032') and sigma<B('1.887')
        print('disk',radius,'u',u.str(10),'alpha error',a.str(10),'beta error',b1.str(10))
        print('T error',c.str(10),'he error',d.str(10),'ell',ell.str(10),'ell error',delta.str(10),'sigma',sigma.str(10))
    print('PASS complex disk estimates at radius .001')

if __name__=='__main__':
    n=1001
    R,a,b=solve(n,350)
    Q=raw(R,a,b,n)
    check(R,Q)
    disks()
