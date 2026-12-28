"""Finite chart on the small contour. Keep the regular power argument exact."""
from nodes120 import C,B,ctx,S,raw
from grid121 import mesh,model,solve,setup
from time import perf_counter
if not __debug__:raise ValueError('enable assertions')
from triangle122 import compose
def series_compose(be,h,v,W):
    L=len(v[0])
    assert L%2==1
    m=(L+1)//2
    ctx.cap=m
    ell=(be/(h*v[1][2]*64**3)).sqrt()
    assert abs(ell-B('1.5608'))<B('.01')
    scale=64*ell*W
    f=(-be*S([1,W**2/h]).log()).exp()
    q=S([0,1])*f*f
    out=[]
    for row in v:
        coeff=[C(0)]
        p=C(1)
        for u in row:
            p*=scale
            coeff.append(u*p)
        even=S(coeff[::2])(q)
        odd=f*S(coeff[1::2])(q)
        assert min(even.prec,odd.prec)>=m
        out.append([(even,odd)[i%2][i//2] for i in range(L+1)])
    return out

def chart(i,d,models,detail=False):
    start=perf_counter()
    ctx.dps=d+40
    z=mesh(i)
    a,b,h=solve(z,models,d)
    sig=(2*b-1)/h
    assert abs(sig)<2 and abs(a-B('.9575'))<B('.001')
    v=raw(z,a,2001)
    if detail:print('raw',i,perf_counter()-start,flush=True)
    ctx.dps=2710
    v=compose(b,h,v,B('.00724'))
    width=sum(t.rad() for row in v for t in row)
    if detail:print('composed',i,perf_counter()-start,width.str(7),flush=True)
    assert width<B('1e-1190'),width.str(8)
    ans=[[z,a,sig,h],*v]
    assert all(sum(t.rad() for t in row)<B('1e-1190') for row in ans)
    if i==0:
        assert all(t.imag.contains(0) for row in ans for t in row)
        ans=[[t.real for t in row] for row in ans]
    return ans
