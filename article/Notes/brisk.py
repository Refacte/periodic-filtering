"""Secant certificates, Theorem 58. Default path needs Python 3.10+ only."""
from math import isqrt
from fractions import Fraction as Q
from bridge import circle, series, logratio, polynomial, _exp, inverse
from ladder import table, coefficients

def raw(L,J,D,m,terms,pi,seed,k):
    H=1<<D
    N=10*m
    V=(4*pi*pi*H)//(L*L)
    assert 0<=V*J*J<=41*H
    a=-H
    for _ in range(N):
        a+=(a*a+V*H)>>(D+1)
    y=seed
    for _ in range(k+2+N):
        assert y>H
        y=1+isqrt((2*y-H-V)*H-1)
    b=y-H
    assert 4*H<=5*N*min(-a,b) and N*max(-a,b)<=3*H
    # Divide the phase equation by C. Only a fixed number of final
    # operations involve fractions and each has O(D) bits.
    psi=Q(series(V,D,2),H)
    ell=Q(series(V,D,1),H)
    inv=psi+Q(V,H)*ell**2/(4*psi)
    gam=ell/(2*psi)
    def ang(x):
        return Q(2*series((V*H*H)//(x*x),D,2),x)
    def poly(x):
        return polynomial(terms,m*x,m*m*V,D)
    lg=Q(logratio(b*b+V*H,a*a+V*H,D),H)
    val=(J-2-2*N+Q(poly(b)-poly(a),H))*inv+ang(b)-ang(a)-gam*lg
    return (val.numerator*H)//val.denominator

def precision(J,N,p,b):
    n=J.bit_length()
    d=b+2*n+8*(b+n).bit_length()+70
    E=2*(J+18*N**3)+30*(d+N+32)*N*N+1000*(J+N+1)
    return max(17,b+12,p+9+E.bit_length())

def brisk(t,J,b,stats=None,method=table):
    """Return positive rational endpoints, relative width <= 2**(-b)."""
    if not __debug__:raise RuntimeError("enable assertions")
    if not (isinstance(t,(int,Q)) and 1<=t<=2 and isinstance(J,int)
            and J>=20 and isinstance(b,int) and b>=1):
        raise ValueError('rational 1<=t<=2 and integers J>=20, b>=1 required')
    t=Q(t)
    n=J.bit_length()
    p=max(1,b+7-n)
    m=(p+13)//2
    N=10*m
    if stats is not None:
        for key in ('branch','p','m','N','D','widths','steps','updates','s'):
            stats.pop(key,None)
        stats.update(m=m,N=N,p=p)
    if J<32*N:
        if stats is not None:stats.update(branch='direct')
        a,c,e=inverse(t,J,b,'plain')
        assert e==0 and 0<a<=c<=a*(1+Q(1,1<<b))
        return a,c
    D=precision(J,N,p,b)
    H=1<<D
    if stats is not None:stats.update(D=D)
    pi=circle(D)
    def window(l,u):
        return Q(2*(pi-32),u)**2,Q(2*(pi+32),l)**2
    lo,hi=window(J*H,(J+3)*H)
    if hi<=lo*(1+Q(1,1<<b)):
        if stats is not None:stats.update(branch='elementary')
        return lo,hi
    k=(D-1).bit_length()
    seed=int(2*H*_exp(t*(1<<k),D))
    terms=coefficients(m,D,method)
    l,u=J*H,(J+3)*H
    unit=1<<(D-p)
    def residual(x):
        return raw(x,J,D,m,terms,pi,seed,k)-x
    widths=[u-l]
    while (w:=u-l)>2*unit:
        a,c=residual(l),residual(u)
        assert (a-c)*4>=3*w
        center=l+(a*w)//(a-c)
        radius=unit//16+(w*w+128*H-1)//(128*H)
        l,u=max(l,center-radius),min(u,center+radius)
        assert 0<=u-l<w
        widths.append(u-l)
    assert len(widths)-1<=2+(p+1).bit_length()
    a,c=window(l,u)
    if stats is not None:
        count=2*(len(widths)-1)
        stats.update(branch='secant',widths=widths,updates=count,steps=count*(2*N+k+2))
    assert 0<a<=c<=a*(1+Q(1,1<<b))
    return a,c

def order(t,J,k):
    if not (isinstance(k,int) and k>=0 and isinstance(J,int) and J>=20):
        raise ValueError("integer k>=0 and J>=20 required")
    return brisk(t,J,(2*k+3)*J.bit_length())

def compressed(R,M,b):
    from phasefast import _normalize
    if not __debug__:raise RuntimeError("enable assertions")
    if not (isinstance(R,(int,Q)) and R>0 and isinstance(M,int) and M>=0
            and isinstance(b,int) and b>=1):raise ValueError("invalid input")
    t,J=_normalize(Q(R),M)
    if J<20:
        if 2*R >= (b+16)*(1<<M):
            # Terminal time 1. Same rounded log two as inverse._logtwo,
            # accumulating over a common denominator with no repeated gcd.
            D=b+16
            a=2*Q(R)/(1<<M)
            p=D+(-(-a.numerator//a.denominator)).bit_length()+5
            num,den=0,1
            for j in reversed(range(p)):
                num,den=18*den+(2*j+1)*num,9*(2*j+1)*den
            z=(num<<(p))//(3*den)
            L,U=Q(z,1<<p),Q(z+2,1<<p)
            e=a//U
            top=4*_exp(a-e*L,D)
            return top/(1+Q(16,1<<D))-5*Q(1,1<<min(e,D)),top,e
        return inverse(R,M,b,'plain')
    return (*brisk(t,J,b),0)

if __name__=='__main__':
    from bridge import bridge
    for j,b in [(20,1),(3200,6),(10000,48),(30000,64),(1000000,72),
                (2**100+1,170),(2**800+1,850),(2**700,112)]:
        for t in (Q(1),Q(2),Q(4,3),2-Q(1,2**400)):
            s={}
            a,c=brisk(t,j,b,s)
            l,u=bridge(t,j,b)
            assert max(l,a)<=min(c,u)
        print(j.bit_length(),b,s['branch'],s.get('D'),s.get('updates'))
    for m in (7,12,25,64):
        j=320*m
        b=2*m-12-7+j.bit_length()
        for i in (j-1,j,j+1):
            for t in (Q(1),Q(2),Q(7,6)):
                a,c=brisk(t,i,b)
                l,u,e=inverse(t,i,b+10,'plain')
                assert not e and max(l,a)<=min(u,c)
    for r,M,b in [(Q(1,7),0,6),(Q(1<<400),67,123),(Q(32),1,16),
             (Q(64),0,112),(Q(159,10),0,16),(Q(1),190,70),(Q(4,3),10**60,145)]:
        a,c,e=compressed(r,M,b)
        if M<1000:
            assert (a,c,e)==inverse(r,M,b,'plain')
        assert 0<a<=c and c/a<=1+Q(1,1<<b)
    print('PASS 32 matched comparisons, 36 threshold tests and 7 compressed targets')

