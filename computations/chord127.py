"""Radial differences of the primitive. No unknown trace is evaluated here."""
from flint import arb as B,ctx
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from adverse126 import C,co,geo
if not __debug__:raise RuntimeError
ctx.prec=1300
s=B(2)**-236
R=s.exp()
assert 1<R<1+B(2)**-235
a=(1+B(2).sqrt()).log()
def g(x):return (-(-x).expm1())**2/x
def f(x):return (x.expm1()+(-x).expm1())/x
c=g(a)
assert c.overlaps(g(2*a)) and g(a/2)<c and g(4*a)<c
assert f(250*2**226*s)<c<f(250*2**227*s)
print('equal endpoints',a.str(15),c.str(15))
assert all(C(m)>1 for m in range(249,800))
assert 800*geo(800)<min(co[0])-577
assert 1+sum(max(t)/((250*2**112-11)**i) for i,t in enumerate(co,1)) < 1+B('1e-33')
assert f(250*2**112*s)<c
print('PASS dyadic cover, 227 interior scales and one crossing')
def invert(fn,t,lo,hi,inc):
    assert (fn(lo)<t<fn(hi) if inc else fn(lo)>t>fn(hi))
    for j in range(470):
        u=(lo+hi)/2
        if fn(u)<t:
            if inc:lo=u
            else:hi=u
        elif fn(u)>t:
            if inc:hi=u
            else:lo=u
        else:raise AssertionError
    return lo.union(hi)
def floor(v):
    u=v.floor().unique_fmpz()
    assert u is not None
    return int(u)
for tau in ['.39','.38','.35','.30','.25','.10','.05','.01','.001']:
    t=B(tau)
    l=invert(g,t,B(2)**-30,B('1.25'),True)
    u=invert(g,t,B('1.26'),2/t,False)
    z=invert(f,t,B(2)**-30,B(1),True)
    ratio=u/l
    n=floor((z/(250*s)).log()/ratio.log())+1
    assert 250*ratio**(n-1)*s<z<250*ratio**n*s
    k=250; i=0
    while k*s<z:
        nxt=floor(ratio*k)+1
        assert nxt-1<ratio*k<nxt
        k=nxt;i+=1
    assert k*s>z
    print(tau,'ratio',ratio.str(8),'continuous',n,'integer',i)
print('PASS optimal counts at fixed common threshold, ignoring extra reserves')