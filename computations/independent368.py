"""Independent checks on the interpolation certificate, no paths launched.
Run python -B independent368.py from package root, assertions enabled.
"""
import contextlib,io,runpy
from flint import arb as B,acb as C,ctx
assert __debug__
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path('ambiguity135.py')
u,v,z,c,nodes,root,arb,samples=(d[k] for k in ('u','v','gaps','c','nodes','root','arb','samples'))
assert len(u)==12
# Signed transform phase, including conjugate representatives and real node.
ctx.prec=6400
t=nodes[0].real
for i in range(1,245):
    t+=2*(nodes[i]*root(-370*i,489)).real
assert abs(t/489-c[370])<B('1e-1800')
# Direct Horner kernel, no ratio, special case or division at coincident nodes.
ctx.prec=680
def K(w):
    a=C(1)
    for h in range(458):
        a=a*w+1
    return a/459
G=[[K(root(i-j,744)) for j in u] for i in u]
t=[C(v[j,0].real.mid(),v[j,0].imag.mid()) for j in range(12)]
assert all(x.is_exact() for x in t)
b=[root(-371*i,744)*z[i] for i in u]
D=max(sum(abs(q-int(i==j)) for j,q in enumerate(row)) for i,row in enumerate(G))
eps=max(abs(y-sum(a*x for a,x in zip(row,t,strict=True))) for row,y in zip(G,b,strict=True))
assert D<B('.984') and eps<B('1e-45')
L=[abs(x)+B('1e-45')/B('.016') for x in t]
assert sum(L)<B('.872')
def gap(i):
    charge=sum(L[j]*abs(K(root(i,489)*root(-k,744))) for j,k in enumerate(u))
    return arb(samples[i][2])*10**1615-charge
slack=min(gap(i) for i in range(245))
assert slack>B('2.900')
print('PASS direct phase 370, direct sum kernels, midpoint residual <1e-45')
print('max defect',D.str(10),'coefficient cost',sum(L).str(10),'min slack',slack.str(10))
