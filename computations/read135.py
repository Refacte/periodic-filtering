"""Two rigorous transforms, calibrated error and optimized tests. No readout from partial data.
By default use the included 489-node calculation. For a complete 744-node calculation
use python -B read135.py DIRECTORY 4001, DIRECTORY 4401 or DIRECTORY 6751 from the package root.
"""
from flint import arb as B,acb as C,ctx
from math import factorial
from fractions import Fraction as F
import sys
from docket134 import P,read,stats,sha
from boxes133 import parity
from rolling134 import windows
assert __debug__
def load(N,L,g):
    assert sha(P('fourier134.py'))=='cdd033ef04a9a85b6fb10f4ac75f812e68b1822b2a245b23835a3140966ef656'
    assert sha(P('middle134.py'))=='63f0900e8a080f8d1eb01f318aace75e1f93b26cf3eae6b47238e2cef3fb4ff1'
    if L==4001:
        from package543 import validated
        return validated(g)
    return read(g,N,L)
def number(x):return B(x.numerator)/x.denominator
def two(d,N,bits):
    assert list(d)==list(range(N//2+1))
    ctx.prec=bits
    r=B(59)/10**7
    raw=[];weighted=[]
    for i,(x,y,_) in d.items():
        p=C(number(x),number(y))
        assert p.is_exact() and abs(p)<2
        z=r*C(B(2)*i/N).exp_pi_i()
        raw.append(p)
        weighted.append(-p*(1-z).log()/(2*z))
    def transform(v):
        u=C.dft(v+[p.conjugate() for p in v[(N-1)//2:0:-1]])
        assert len(u)==N and all(a.imag.contains(0) for a in u)
        return [a.real/N for a in u]
    h=transform(raw)
    first=transform(weighted)
    # Apply the elementary log Taylor weights by cyclic convolution instead.
    m=330 if N==489 else 480
    t=r**m/(1-r)
    w=[r**i/(2*i+2) for i in range(m)]
    def val(k):
        second=sum(h[(k-i)%N]*x for i,x in enumerate(w))+B(0,t)
        assert first[k].overlaps(second)
        return first[k].intersection(second)
    return val
def estimate(N,L,d):
    assert (N,L) in [(489,2351),(744,6751),(744,4401),(744,4001)]
    K=369 if L==2351 else 543
    A0=226*227
    mean,peak=stats(d,N)
    val=two(d,N,6000 if N==489 else 8650)
    r=B(59)/10**7
    A=2*B.pi()**2
    b=B('4503063780.4878928094','1e-8')
    price={4001:'1.02e-32',2351:'3.70e-7',4401:'7.58e-31',6751:'1.2e-29'}
    # Analytic comparisons from compact134 and scheme134.
    caps=[('1.67','1.4e-45'),('1.22','2e-148'),('.977','2e-240')]
    if L==6751:caps.append(('.31','1e-874'))
    if N==489:
        assert mean<F('1e-1614')
        caps[1]=('1.22','1e-155')
        price[2351]='5e-6'
    s=10**8
    box={}
    print('grid, spatial degree, K, mean and peak',N,L,K,number(mean).str(9),number(peak).str(9))
    for k in range(270,K+1):
        H=val(k)
        W=A**k/(factorial(k-1)*b)
        aliases=sum(B(c)/(B(g)**k*((B(g)/(4096*r))**N-1)) for g,c in caps)
        held=4096**62*r**N/(1-r**N)
        spatial=B(price[L])
        if L==2351:
            # Unrounded order-specific comparison, reach134.
            wall=B('.2')*21000*(B('1.155')/(B('.03076')*B(21000).sqrt()))**2352
            spatial=W*4096**k*(B(21000)/2450)**(k+5)*wall*18*88008/B('.81')*B('1.001')
            assert spatial<B(price[L])
        fee=W*(4096**k*aliases+held+number(mean)/r**k)+spatial
        if k==K:print('last G costs',spatial.str(9),(W*4096**k*aliases).str(9),(W*number(mean)/r**k).str(9))
        gauge=W*B('.15444')/(B(k+1)**B('1.5')*B('.20289')**(k+1))
        assert gauge<B('1e-15')
        value=W*(-1)**k*H/r**k
        assert value.rad()<B('1e-13')
        G=value+B(0,fee)+B(0).union(gauge)
        assert G.rad()<B('.011' if L==2351 else '1e-12')
        x=G*(k-1)*(k-2)/A0
        lo=int((s*x).lower().floor().unique_fmpz())
        hi=int((s*x).upper().ceil().unique_fmpz())
        assert lo<hi
        print('X',k+1,lo,hi)
        box[k]=(F(lo*A0,s*(k-1)*(k-2)),F(hi*A0,s*(k-1)*(k-2)))
    def ratio(k):return F(k-21,k+3)
    c=F('1.000001')
    def gap(k):
        v=box[k][0]-ratio(k)*box[k-2][1]
        return min(v,v/c)-1+ratio(k)
    def floor(t):return t.numerator*s//t.denominator
    lower,i=min((min(v[0],v[0]/c),k) for k,v in box.items())
    q,j=min((gap(k),k) for k in range(272,K+1))
    print('lower normalized x1e8 and location',floor(lower),i)
    print('lower fixed gap x1e8 and location',floor(q),j)
    norm={k:(v[0]/c,v[1]) if v[0]>=0 else (v[0],max(v[1],v[1]/c)) for k,v in box.items()}
    print('box over first block or prefix',parity(272,K,norm))
    def deficits(k):
        a,b=norm[k]
        return max(F(0),1-b),max(F(0),1-a)
    for n in [272,273]:
        v=list(windows(deficits(n-2),((ratio(k),deficits(k)) for k in range(n,K+1,2))))
        print('rolling maximum',n,max(w for i,j,w in v))
    if N==489:
        for k in [370]:
            U=A**k/(factorial(k-1)*b)
            assert U.overlaps(W*A/(k-1))
            nominal=U*val(k)/r**k
            bill=U*number(mean)/r**k
            print('next center without gauge and measurement alone',nominal.str(14),bill.str(14))
            assert B('6.74201689')<nominal<B('6.74201690') and B('27.99524683')<bill<B('27.99524684')
        assert lower>1 and q>0
        print('PASS two transforms, reserve, positive gaps and conditional signs')
    return box
if __name__=='__main__':
    if len(sys.argv)==1:g,N,L=P('circle134'),489,2351
    else:
        assert len(sys.argv)==3
        g,N,L=P(sys.argv[1]),744,int(sys.argv[2])
        assert L in (4001,4401,6751)
    estimate(N,L,load(N,L,g))
