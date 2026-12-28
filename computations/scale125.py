"""Scalar checks for the absolute Gevrey bound and the numerical excursion disk."""
from gauge116 import source,cubic
from flint import arb as R
from fractions import Fraction as Q
from math import factorial
if not __debug__:raise ValueError()
def data():
    r,x,b,l=source()
    t=cubic(x,-(l/2).exp())
    for f in (x,b,t):
        print('germ',f.p[0].str(8),f.bound().str(8))
        assert f.bound()<10
    assert r>R('.20') and t.p[0]-t.e>R('.20')
    assert Q(2,10**14)*10000<Q(1,10**8)
    # parameter disk kappa=1e-14. Shift estimate at .01/sqrt(j)
    assert Q(2,100)/100*4<Q(1,100)
    # off-diagonal shift and nonlinear majorants
    D=10**50
    u=Q(200,D)
    a=8*4*100*4
    assert 10**22*(10**6*2*u*u/(1-u)+10**6*32*(Q(a,D)/(1-Q(a,D))))<1
    print('PASS shift and nonlinear majorant')
    # central track and growing degree at cost n
    assert 60*6*100*D**59*factorial(60)<10**3100
    assert 100*D**60*factorial(61)*2**61<10**3120
    assert 2*D*40*4*4*10**130<10**200
    # m=10^400 n. 4^-floor(m/20)+ harmless, <=10^-130(2n+1000)
    assert 130*1002 < 10**400//80
    assert 130*2-30>200
    assert 130*1000-400*8>120000
    print('PASS prefix and outer annulus powers')
    # J coefficient bound 10^350 (10^35001)^j * j!
    assert 15*35003+350<526000
    assert 526001<3*180000 and 526020<2*300000
    print('PASS log coefficient envelope and q remainder exponents')
if __name__=='__main__':data()
