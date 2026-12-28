"""Check substitution, signs, the delayed derivative and rejection paths independently."""
from pathlib import Path
from flint import ctx,arb as B,acb as C
import accelerate122 as a, triangle122 as t, nodes120 as original
import station121 as st
from reconstruct121 import parse
from recoverycheck122 import sample
if not __debug__:raise RuntimeError('enable assertions')
def test():
    ctx.dps=180
    for i in (0,51,107,161,214):
        z=a.mesh(i)
        h=-(1-z).log()
        b=(1+h*C('1.88'))/2
        L=85
        v=[[C(k+1,(-1)**k)/(k+2)**3 for k in range(L)] for _ in range(2)]
        W=B('.00724')
        v[1][2]=b/(h*C('1.5608')**2*64**3)
        w=t.compose(b,h,v,W)
        for g in (a.series_compose(b,h,v,W),original.compose(z,b,h,v,W)):
            assert all(len(r)==L+1 for r in g)
            assert all(x.overlaps(y) and x.rad()<B('1e-80') and y.rad()<B('1e-80')
                       for row,p in zip(w,g) for x,y in zip(row,p))
        d=z*63
        time=-11*z
        rate=C('.957')+z
        c=1-2/(1+(2*rate).exp())
        R=(-4*rate).exp()
        f,u,k,g,b0=st.calc(1+d,time,rate,c,-2)
        F,V=st.delayed((d,time),rate,c,R)
        both=(R*(f+4*b0),R*(u+4*(rate*g-b0)/(1+d)),R*(k+4*rate*b0))
        assert all(x.overlaps(y) and abs(x-y)<B('1e-165') for x,y in zip(both,(F[1],V[2],V[3])))
    print('PASS triangular substitutions overlap both power-series implementations on 850 coefficients')
    print('PASS shared exponentials and delayed Jacobian on five complex or real test points')
    ctx.dps=1260
    src=Path('imag121.log').read_text()
    assert parse(src,107).is_finite()
    failures=[src.replace('at 6381510','at 6381511'),src.replace('node 107','node 108'),src.replace('sample 107 imag','sample 107 real'),src.replace('1.01e-1106','2.01e-1106'),src+src]
    for s in failures:
        try:sample(s,107)
        except (ValueError,AssertionError):pass
        else:raise AssertionError('fault escaped')
    print('PASS altered radius, node, component, coordinate width and duplicate marker rejected')
if __name__=='__main__':test()
