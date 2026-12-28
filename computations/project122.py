"""All later orders from the last six readings and two independent contour inputs.
No input to this program verifies the actual outer or jump hypothesis.
"""
from flint import arb as B,arb_mat,ctx
import math,io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import norm115 as a
if not __debug__:raise RuntimeError
from functools import lru_cache
def form(x):return B(x.numerator)/x.denominator
def ff(m,j):return math.prod(range(m+1-j,m+1))
@lru_cache(None)
def beta(m):return B(3628800)/ff(m,11)
@lru_cache(None)
def bounds(m):
    n=m+2
    J=lambda j:form(a.h(n,j))*(2*B.pi()**2)**j/(B.pi()*ff(m,j))
    b=B('4503063780.4878928094','1e-8')
    lead=1 if n%2 else 1+2*B('241.7255','.0005')/b
    u=lead+sum(J(j) for j in range(1,11))*B(1,'1.001e-7')/b
    geo=(2*B.pi()**2)**(m+1)*form(a.C)/(b*math.factorial(m)*form(a.R)**n*n*B(n).sqrt())
    return u-geo,geo,u
def budget(E0,Q0,delta):
    ctx.dps=105
    rho=B('1.1')
    b=B('4503063780.4878928094','1e-8')
    E,Q=B(E0)/b,B(Q0)/b
    limit=900
    fee=B(0)
    plain=B(0)
    for j in [239,240]:
        prefix=list(range(j,245,2))
        assert len(prefix)==3
        def jump(m,n):return Q**2*beta(j)*beta(m+n-j)
        def outer(m):return E*rho**(-m)
        G=arb_mat([[jump(m,n)+(outer(m)**2 if m==n else 0) for m in prefix] for n in prefix])
        D=G.inv()
        for m in range(j+6,limit,2):
            vec=arb_mat([[jump(m,n)] for n in prefix])
            c=D*vec
            h=[c[l,0].mid() for l in range(3)]
            # Use certified coefficients directly, without assuming optimality or an accurate solve.
            cut=jump(m,m)-2*sum(x*jump(n,m) for x,n in zip(h,prefix))+sum(
                x*y*jump(n,k) for x,n in zip(h,prefix) for y,k in zip(h,prefix))
            arc=outer(m)**2+sum((x*outer(n))**2 for x,n in zip(h,prefix))
            C,g,_=bounds(m)
            assert C>1 and cut>0
            ratio=(arc.sqrt()+cut.sqrt()+B(delta)*sum(map(abs,h)))/C
            fee=fee.max(ratio)
            plain=plain.max((outer(m)+jump(m,m).sqrt())/C)
        assert outer(limit)+jump(limit,limit).sqrt()<B('.1')
    assert bounds(limit)[1]<B('.01') and 2*B.pi()**2/form(a.R)<limit
    print(E0,Q0,delta,'maximum through m=899',fee.str(8),'without readings',plain.str(8))
    return fee

def compare(data):
    # All assertions concern the given interval inputs, including their radii.
    ctx.dps=115
    for n in range(241,247):
        m=n-2
        d=data[n]*(227*226)/(m*(m-1))-bounds(m)[0]
        print('collar input',n,d.str(12))
        assert abs(d)<4

if __name__=='__main__':
    assert budget('5e20','1.5e31','4')<B('.86')
    assert budget('1e21','1e31','1.12')<B('.963')
    assert budget('5e20','1.9e31','1.12')<B('.982')
    print('PASS conditional bounds for every order from 247. Physical contour inputs unverified.')
