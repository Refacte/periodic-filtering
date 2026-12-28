"""One-sided jumps with no bound on their constant term.
Check all finite costs by Arb. The analytic hypotheses are external."""
from math import comb
from functools import lru_cache
from green123 import ctx,B,seeds,phi,q,F,bounds
if not __debug__: raise ValueError
ctx.dps=95
b=B(4503063779)
S=B(3628800)/F/b
rho=B(11)/10
@lru_cache(None)
def T(m,i=10):
    return sum(comb(m,l)*10**(i-l) for l in range(i+1))*B(10)**(m-i)/B(11)**m
def p(m):return 1-T(m)
@lru_cache(None)
def mean(m):return 11*(1-T(m,11))/(p(m)*(m-11))
@lru_cache(None)
def e(m):return phi(m)*10**21*rho**(-m)/b
def step(E,L):
    z=B(0)
    for m in range(245,600):
        r=p(m)/p(m-2)
        assert r>1
        loss=407*((m-245)//2)*(r-1)+E*(e(m)**2+(r*e(m-2))**2).sqrt()+p(m)*L*S*(mean(m-2)-mean(m))
        assert loss<407
        z=max(z,loss.upper())
    print('one step',E.str(4),L.str(4),'maximum',z.str(9))
    assert 600*T(598)<B('.0001') and T(600,11)<B('.00001') and p(598)>B('.99')
    assert e(598)<B('.0001') and (B(599)/598)*(B(599)/588)<rho
    assert L*S*(B(22)/587/589+11*T(600,11)/589/p(600))<100
def witnesses(E,L,dk):
    minr=None
    for m in range(245,600):
        I=[i for i in dk if (m-i)%2==0 and i<245]
        g=[(dk[i]/p(i)+q(m)/p(m)-S*L*(mean(i)-mean(m))).lower() for i in I]
        c=[(p(i)/e(i))**2 for i in I]
        w=(p(m)/e(m))**2
        # Any nonnegative proposals work, even when the active set is ambiguous.
        active=list(range(len(I)))
        for _ in range(len(I)+1):
            t=sum(c[i]*g[i] for i in active)/(w+sum(c[i] for i in active))
            new=[i for i in active if g[i]>t]
            if new==active:break
            active=new
        a=[(c[i]*(g[i]-t)).mid() if i in active else B(0) for i in range(len(I))]
        assert all(x>=0 for x in a) and sum(a)>0
        numerator=sum(x*v for x,v in zip(a,g))
        den=(sum(a)**2/w+sum(x*x/y for x,y in zip(a,c))).sqrt()
        assert numerator>E*den,(m,numerator/den)
        r=numerator/den
        if not minr or r<minr[0]:minr=(r,m,len(active))
    print('joint',E.str(5),L.str(5),'lower',minr[0].str(9),'at',*minr[1:])
    assert dk[243]>0 and dk[244]>0
    assert B('.99')*phi(600)-S*L*mean(243)>E*(2*e(243)+e(600))
    assert bounds(600)[1]<B('.01')
if __name__=='__main__':
    d=seeds()
    for E,L in [('.1',5),('.05',11),('.14',1)]:
        step(B(E),B(L)*10**32)
    for E,L in [('1.41',0),('1.23',5),('1.11',10),('.80',15)]:
        witnesses(B(E),B(L)*10**32,d)
