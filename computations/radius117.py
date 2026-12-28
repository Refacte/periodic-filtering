"""Finite spatial chart bounds, run from the edition root with assertions enabled."""
from flint import arb as B, acb as Z,ctx
from math import factorial
if not __debug__:raise RuntimeError("enable assertions")
ctx.prec=256

def est(D,s,allow):
    M=641
    D,s,allow=map(B,(D,s,allow))
    rho=B('.00251') if D<B('.003') else B('.00625')
    # Radius .01 coefficient norms from gauge117.log, and alpha_c to 7 places.
    assert D<B('.01') and B('.012443')*D/B('.01')+B('1e-7')<rho
    E=B('1.60')
    assert B('1.593')<E and B('.20524847')+B('.003306')<B('.209')
    assert B(1).cosh()<B('1.55') and B(1).sinh()<B('1.18')
    assert B('.5')+B('.00962')<1
    a=Z(B('.957504',rho),B(0,rho))
    c=a.tanh()
    r=(-4*a).exp()
    g=a.cosh()
    b=a.sinh()
    d=a*g-b
    p0,p1=2+c,2-c
    u0,u1=a*b+(2+c-4)*d,-r*(a*b+(2+c)*d)
    v0,v1=d+(2+c-4)*a*b,-r*(d+(2+c)*a*b)
    d1=p0*v1+p1*v0+u1-u0
    d2=p1*v1-u1
    assert abs(a)<1 and abs(b)<B('1.18')
    A=[B(0),B('1.42')]
    T=[B(0),B(1)]
    assert abs(2*c)>D*abs(p1) and (2+D)/(abs(2*c)-D*abs(p1))<A[1]
    Y=[B(0),A[1]+T[1]]
    W=[None,[B(0),Y[1]],[B(0),B(0)],[B(0),B(0)]]
    taps=[]
    exact=[]
    F3=g*a**3/6-(b*a*a/2-d)
    U2=[B(0),B(0)]
    V2=[B(0),B(0)]
    for i,j in [(0,2),(1,1),(2,0),(0,3),(1,2),(2,1),(3,0)]:
        F=(b,d,b*a*a/2-d,F3)[i]
        G=(g,a*b,g*a*a/2,b*a**3/6)[i]
        exact.append((a**j/factorial(j)*(G+(c-2-j/a)*F),a**j/factorial(j)*(G+(c+2-j/a)*F)))
        l=abs(a**j/factorial(j)*(G+(c-2-j/a)*F))
        z=abs(a**j/factorial(j)*(G+(c+2-j/a)*F))
        taps.append((l.upper(),z.upper()))
    logd=-(1-D).log()
    for n in range(2,M+1):
        x=(1+D)**((n+1)//2)
        rad=(n-1)*logd/2
        if n%2:
            q=1+x
            h=(1-D)*(n-1)/2*(D*2-logd)*(-rad/2).exp()*(2-(rad/2).sinh()/(rad/2))
            p=abs(2*c)+abs(p1)*(x-1)
        else:
            q=x-1
            h=2*(1-D)*(-rad/2).exp()*(rad/2).cos()
            p=4+abs(p1)*q
        gap=abs(d1)-abs(d2)*(1+D+x)
        vv=abs(v0)+abs(v1)*x
        uu=abs(u0)+abs(u1)*x
        den=(gap*h).lower()
        assert gap>0 and h>0 and den>0 and rad<B.pi(),n
        C=[sum(U[i]*V[n-i] for i in range(1,n)) for U,V in ((T,T),(A,T),(A,A))]
        d=q*C[1]
        U2.append(C[0].upper())
        V2.append(C[2].upper())
        C+= [sum(U[i]*V[n-i] for i in range(1,n)) for U,V in ((T,U2),(A,U2),(T,V2),(A,V2))]
        J=sum(i*Y[i]*W[3][n-i] for i in range(1,n))/n
        K=sum(Y[i]*W[3][n-i] for i in range(1,n))
        R=abs(r)*x
        b0=sum((l+R*z)*v for (l,z),v in zip(taps,C))
        H=(1+R)*B('1.55')+(abs(c-2)+R*abs(c+2))*B('1.18')
        y=b0+H*J+B('1.18')*(1+R)*K
        an=(q*y+vv*d)/den
        tn=(uu*d+p*y)/den
        if n==2:
            err=Z(B(0,D),B(0,D))
            z=-1+err
            x2=1+err
            a1=(1-z)/(p0+p1*z)
            e2=(x2-1)*a1
            f2=sum((L-r*x2*U)*a1**i for i,(L,U) in enumerate(exact[:3]))
            de=p0+p1*x2
            du=u0+u1*x2
            dv=v0+v1*x2
            den0=de*dv-(x2-1)*du
            an=abs(((x2-1)*f2-dv*e2)/den0)
            tn=abs((du*e2-de*f2)/den0)
        if n==3:
            assert abs(2*c)>abs(p1)*(x-1)
            tn=B('.209')/D
            an=q*(tn+C[1])/(abs(2*c)-abs(p1)*(x-1))
        A.append(an.upper())
        T.append(tn.upper())
        Y.append(A[n]+T[n])
        r2=sum(i*Y[i]*W[1][n-i] for i in range(1,n))/n
        W[3].append((sum(i*Y[i]*W[2][n-i] for i in range(1,n))/n).upper())
        W[2].append(r2.upper())
        W[1].append((Y[n]+r2).upper())
    assert 2*D-logd>s*s
    X=E*s/(1-s*s/(2*D-logd))
    bound=sum(y*X**i for i,y in enumerate(Y))
    assert bound<allow
    print('PASS degree 641, mesh',D.str(3),'spatial',s.str(3),'bound',bound.str(9))
if __name__=='__main__':
    est('.002','.010','.050')
    est('.005','.014','.068')
