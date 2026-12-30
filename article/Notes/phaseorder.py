"""Certified fifth- and seventh-order windows. Standard-library exact arithmetic.
The analytic constants are certified independently in phaseguard.py and phasewave.py.
"""
from fractions import Fraction as Q
from math import ceil, isqrt
from phasepoly import P, C
from phasefast import _pi, profile
from jet import coefficient, log_interval, mul, sub
from inverse import _exp

def add(*terms):
    return sum(x for x,y in terms),sum(y for x,y in terms)

def scale(c,a):
    return mul((c,c),a)

def grid(a,h):
    return Q(a[0]*h//1,h),Q(ceil(a[1]*h),h)

def sites(t,N,d):
    H=1<<d
    l=u=-H
    A=B=E=F=0
    for _ in range(N):
        E,F=((l+H)*E+A*A)//H,-((-((u+H)*F+B*B))//H)
        A,B=H//2+(H+l)*A//H,H//2-(-(H+u)*B//H)
        l,u=l+l*l//(2*H),u-(-u*u//(2*H))
    assert -H<l<=u<0 and 0<A<=B and 0<E<=F
    pair=lambda i,j:(Q(i,H),Q(j,H))
    neg=(pair(l,u),pair(A,B),pair(E,F))
    k=(d-1).bit_length()
    top=2*_exp(t*(1<<k),d)
    y=int(H*top/(1+Q(8,H)))-2*H
    z=ceil(H*top)
    A,B,E,F=-H,0,-H,H
    for _ in range(k+2+N):
        assert H<y<=z
        y,z=isqrt(H*(2*y-H)),1+isqrt(H*(2*z-H)-1)
        A,B=(A-H//2)*H//y,-((H//2-B)*H//z)
        i,j=E*H-A*A,F*H-B*B
        E,F=min(i//y,i//z),max(-(-j//y),-(-j//z))
    assert H<y<=z and A<=B<0 and E<=F
    return neg,(pair(y-H,z-H),pair(A,B),pair(E,F))

def second(t,m=32):
    """Dyadic bounds on Xi_2(t), m>=16. Requires assertions."""
    if not __debug__:raise RuntimeError('enable assertions')
    assert isinstance(t,(int,Q)) and 1<=t<=2 and isinstance(m,int) and m>=16
    N=32*m
    d=4*m+96
    r=Q(1,m)
    y=r+r*r/2
    # Majorant for all three residual layers at radius 1/m.
    L=Q(4)
    for j in range(3):
        for i in range(1,m-2*j+1):
            L+=abs(P(i,j))*(2*y*y+i*y/2+i*(i-1)*Q(1,8))*y**(i-2)
    a=m+2
    L*=1+3*a*m*m+(Q(9,2)*a*a+27*a)*m**4
    tail=L*Q(12*m*m,N*8**(m-4))
    def I(site):
        x,h,k=site
        assert x[0]*x[1]>0 and min(map(abs,x))>=Q(1,2*N)
        assert max(map(abs,x))<=Q(5,N)
        inv=(1/x[1],1/x[0])
        def power(i):
            return inv if i==1 else mul(inv,power(i-1))
        def poly(j,o=0):
            z=(0,0)
            for i in range(m-2*j,o-1,-1):
                c=P(i,j)*(1 if o==0 else i if o==1 else i*(i-1))
                z=add(mul(z,x),(c,c))
            return z
        y=tuple(sorted(map(abs,x)))
        lg=log_interval(y[0],d)[0],log_interval(y[1],d)[1]
        def linear(*args):
            return add(*(scale(Q(c),power(i)) for i,c in enumerate(args,1)))
        return add(poly(2),scale(Q(-3,80),lg),linear('-19/360','1/24','-1/18','1/4','2/5'),
                   mul(h,add(poly(1,1),linear('1/12','-1/6',1,2))),
                   mul(scale(Q(1,2),mul(h,h)),add(poly(0,2),linear(0,1,4))),
                   mul(scale(Q(1,2),k),add(poly(0,1),linear(-1,-2))))
    neg,pos=sites(Q(t),N,d)
    return grid(add(sub(I(pos),I(neg)),(-tail,tail)),1<<d)

def window(t,J,order=7):
    """Return a W interval. Order 5 uses the optimal constant rounded up.
    Order 7 uses the two-sided signed estimate with C through degree four.
    """
    if not __debug__:raise RuntimeError('enable assertions')
    if not isinstance(t,(int,Q)) or not 1<=t<=2 or not isinstance(J,int) or J<20 or order not in (5,7):
        raise ValueError('normalized rational t, integer J>=20 and order 5 or 7 required')
    n=J.bit_length()
    d=(order+1)*n+16
    p,q=_pi(d)
    h=add((J,J),profile(t,d))
    m=(2*n+20 if order==7 else n+16)
    first=coefficient(t,m,4*m+96)
    if order==7:
        sec=second(t,n+22)
    else:
        sec=(Q(1,20),Q('.08632388210440019213348381'))
    l,u=Q(J),Q(J+3)
    for _ in range((order-1)//2):
        v=(2*p/u)**2,(2*q/l)**2
        v2=mul(v,v)
        phase=(l,u)
        rhs=add(h,mul(v,sub(first,scale(C(1),phase))),
                mul(v2,sub(sec,scale(C(2),phase))))
        if order==7:
            v3=mul(v2,v)
            rhs=add(rhs,mul(v3,sub((Q(-71,1000),Q(-57,1000)),scale(C(3),phase))),
                    scale(-C(4),mul(mul(v2,v2),phase)))
        a,b=grid(rhs,1<<d)
        l,u=max(l,a),min(u,b)
        assert l<=u
    return (2*p/u)**2,(2*q/l)**2

if __name__=='__main__':
    from inverse import inverse
    from jet import jetwindow,meet
    from phase2 import xi2,ball
    from flint import arb
    ts=[Q(1),1+Q(1,1<<100),Q(5,4),Q(4,3),Q(3,2),2-Q(1,1<<100),Q(2)]
    for t in ts:
        a,b=second(t)
        independent=xi2(ball(t))
        assert ball(a)<independent<ball(b)
        meet((a,b),second(t,44))
        for J in [20,21,31,32,63,64,113,255,256,1024]:
            l,u,e=inverse(t,J,112,'plain')
            assert e==0
            for k in (5,7):
                x,y=window(t,J,k)
                assert 0<x<=l<=u<=y
    limits=[('.323','.000171','4.12e-6'),('.00394','6.52e-8','6.78e-11'),('6.86e-13','6.98e-18','7.49e-25'),('6.87e-23','6.98e-28','7.50e-39')]
    for i,j in enumerate([20,100,10**4,10**6,10**10,10**20]):
        widths=[]
        for a,b in [jetwindow(1,j),window(1,j,5),window(1,j,7)]:
            widths.append(b/a-1)
        print('J',j,'old, fifth, seventh',*(float(w) for w in widths))
        if i<len(limits):assert all(w<Q(b) for w,b in zip(widths,limits[i]))
        assert 0<widths[2]<widths[1]<widths[0]
    print('PASS seven independent second coefficients, 140 direct inverse enclosures and six width comparisons')

