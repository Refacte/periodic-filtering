"""Independent profile, phase and minimax checks. Needs python-flint."""
from fractions import Fraction as Q
from math import comb
from flint import ctx,arb
import phasefast as p
from inverse import inverse
from Binary import binary
if not __debug__:raise RuntimeError("enable assertions")

def ball(q):
    return arb(q.numerator)/q.denominator

def certify():
    # Exact rational certificate, with a log enclosure independent of _logfloor.
    def log(x):
        r=(x-1)/(x+1)
        a=sum(2*r**(2*i+1)/(2*i+1) for i in range(60))
        return a,a+2*r**121/(121*(1-r*r))
    x,y=log(Q(3,2))
    a,c=log(Q(2))
    A,B=p.profile(1,64)
    U,V=p.profile(Q(3,2),64)
    L=U-B+x/c
    H=V-A+y/a
    assert Q(4050499615,10**17)<L<H<Q(4050499616,10**17)
    assert Q(2003842556361964177,10**18)<A<B<Q(2003842556361964178,10**18)
    print("Phi(1)",A,B)
    print("Phi(3/2)",U,V)
    print("modulation times 10^17 outward",L*10**17//1,-((-H)*10**17//1))
    # An independent short polynomial on the positive tail only.
    def right(t):
        y=2*(ball(t)*1024).exp()+arb(-1,1)
        for _ in range(12):y=(2*y-1).sqrt()
        x=y-1
        v=2/x-x.log()
        for _ in range(900):
            x=(1+2*x).sqrt()-1
            v+=2/(2+x)+(1+x/2).log()-1
        assert 0<x<1
        return v+x/4-x**2/12+13*x**3/288-113*x**4/3840+arb(0,(4*x**5).upper())
    res=right(Q(3,2))-right(1)+(arb(3)/2).log()/arb(2).log()
    print('independent degree-four ball',res)
    assert res>0 and res.contains(ball(L)) and res.contains(ball(H))
    for m in (6,8,24,38,80):
        cs,q=p._coeff(m)
        for n in range(2,m+2):
            lhs=sum(Q(cs[i]*comb(i,n-i),q*2**(n-i)) for i in range((n+1)//2,n))
            assert lhs==Q((-1)**n*(n-1),n<<n)
        for X in (-3,5):
            assert Q(p._poly(cs,X,8),q<< (8*m))==sum(Q(v,q)*Q(X,256)**i for i,v in enumerate(cs))

def check():
    ctx.prec=320
    certify()
    count=0
    for num in range(16,33):
        t=Q(num,16)
        a,c=p.profile(t,70)
        f,g=p.profile(t,130)
        assert a<=f<g<=c
        for J in [9,19,20,21,40,95,256,513,1536]:
            l,u,_=inverse(t,J,80,'plain')
            low=2*arb.pi()/ball(u).sqrt()-J
            high=2*arb.pi()/ball(l).sqrt()-J
            assert low>0 and high<3
            if J>=20:
                bound=arb(1000)/(J*J)
                corr=arb.pi()**2/(3*J)
                assert low+corr>ball(c)-bound and high+corr<ball(a)+bound
                assert low+ball(l)*(J-2)/12>ball(c)-24*ball(l)
                assert high+ball(u)*(J-2)/12<ball(a)+24*ball(l)
            x,y=p.window(t,J,28)
            assert x<=l<u<=y
            count+=1
    print('direct orbit comparisons',count)
    n=0
    for b in [1,2,3,4,8,12,16,20]:
        j=1
        while j**3<(8192<<b):j+=1
        for J in [j-1,j,j+1]:
            for t in [1,Q(21,16),Q(31,16)]:
                stats=[0,0,0]
                l,u,e=p.solve(t,J,b,stats=stats)
                x,y,f=inverse(t,J,b+16,'plain')
                assert e==f==0 and l<=x<=y<=u<=l*(1+Q(1,2**b))
                if J>=j:assert stats==[0,0,0]
                n+=1
    print('switch comparisons',n)
    for J,b in [(64,40),(256,12),(512,12),(10000,20),(10**10,64),(10**40,256),(10**100,256)]:
        stats=[0,0,0]
        l,u,e=p.solve(1,J,b,stats=stats)
        assert 0<l<u<=l*(1+Q(1,2**b)) and e==0
        print('J bits steps jumps trials width',J,b,*stats,float(u/l-1))
    for t,N,b in [(Q(1,37),91,35),(17,5,60),(2**200,5,80),(Q(3,8),19,52),(Q(7,3),145,20)]:
        l,u,e=p.solve(t,N,b)
        x,y,f=inverse(t,N,b+15,'plain')
        assert l<=x*Q(2)**(f-e)<=y*Q(2)**(f-e)<=u<=l*(1+Q(1,2**b))
    for b in [24,47,100]:
        a=Q(1,2**b)
        for n in [2,3,9,17,33,69]:
            l,u,e,h=p.risk(a,n,b+12)
            x,y=binary(n,a,5*b+2*n+100)
            assert l*a*a*2**e<=a*(1-a)-y<=a*(1-a)-x<=u*a*a*2**e
            assert (ball(u/l)).log()<160*ball(a)+arb(2)**(-b-12)
    print('PASS periodic modulation, critical coefficients, 153 phase windows, 72 switch cases, 7 workloads, 5 scaling and 18 minimax checks')
if __name__=='__main__':check()
