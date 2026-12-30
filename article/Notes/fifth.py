"""Integer enclosures for K. Finite tangent diagnostics use endpoint.py."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("enable assertions")


def k_bound(m=65536,bits=160):
    assert __debug__ and m>0 and bits>=64
    S = 1 << bits
    def step(x):
        return isqrt(S*S//2-(S//2-x)**2)-S//2
    a=b=S//2                 # h_i
    l=r=0                    # s_i
    P=T=0                    # K partial sum
    for _ in range(m):
        c,d=step(a),step(b)+1
        assert 0<c<=d<a<=b<=S//2
        x,y=a-d,b-c          # delta_i
        L=(S*S+(S-2*b)*l)//(S+2*d)
        R=(S*S+(S-2*a)*r)//(S+2*c)+1
        assert 0<L<=R
        e=S*S*S//(S-x)**2-S
        f=S*S*S//(S-y)**2-S+1
        g=(2*S*S)//(3*(S-x))-(R-l)
        h=(2*S*S)//(3*(S-y))-(L-r)+1
        assert 0<e<=f and 0<g<=h
        P+=e*g//S
        T+=f*h//S+1
        a,b,l,r=c,d,L,R
    rem=22*Q(b,S)**3
    return Q(P,S)+Q(2*a,3*S)-rem,Q(T,S)+Q(2*b,3*S)+rem


def pi_bounds():
    # Machin formula, arctangent alternating series
    def atan_bounds(x):
        t=sum((-1)**i*Q(1,(2*i+1)*x**(2*i+1)) for i in range(42))
        return t,t+Q(1,85*x**85)
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    return 16*a-4*d,16*b-4*c


def tangent_bounds(x):
    y=x*x
    sn=cs=0
    term=1
    for i in range(10):
        cs+=term
        sn+=term*x/(2*i+1)
        term=-term*y/((2*i+1)*(2*i+2))
    return sn/(cs+term),(sn+term*x/21)/cs


def check():
    k,K=k_bound()
    assert Q('0.3778459484164633')<k<=K<Q('0.3778459484164829')
    s=10**16
    print('K outer bounds x 1e16', int(k*s), int(K*s)+1)
    pi,Pi=pi_bounds()
    assert Q('36.805630386128')<k*pi**4<=K*Pi**4<Q('36.805630386131')
    print('K pi^4', float(k*pi**4), float(K*Pi**4))
    from endpoint import bracket,shift
    d,D=shift()
    for n in (31,32,63,64,127,128,255,256,511,512,1023,1024):
        a,b,_=bracket(n)
        l,h=n+1+d,n+1+D
        assert 0<pi/h<=Pi/l<1
        u=tangent_bounds(pi/h)[0]
        v=tangent_bounds(Pi/l)[1]
        f=(a-Q(1,2)-v*v/2)*l**5
        F=(b-Q(1,2)-u*u/2)*h**5
        r=(f-K*Pi**4)*l*l
        R=(F-k*pi**4)*h*h
        assert 0<f<=F and 0<r<=R
        if n==1024:
            assert Q('36.80613678')<f<=F<Q('36.80613681')
            assert Q('533.33')<r<=R<Q('533.36')
        print(n, 'R5', float(f),float(F),'R7',float(r),float(R))


if __name__=='__main__':
    check()
    print("PASS dyadic critical sum and twelve finite tangent certificates")
