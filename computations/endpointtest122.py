"""Exact interval tests for the optimal first active Sobolev weight in the tail."""
from project122 import B,ctx,bounds
if not __debug__:raise RuntimeError
ctx.dps=105
for j,C0,L,H in [(245,'24.6661','4.2081','4.2084'),(246,'24.2469','4.1832','4.1836')]:
    t=bounds(j)[0]
    assert B(C0)<t<B(C0)+B('.0001')
    def pivot(m):
        return (t/bounds(m)[0]).log()/(B(m)/j).log()
    p=pivot(j+1)
    assert B(L)<p<B(H)
    r=B(0)
    for i in range(j+2,600):
        assert bounds(i)[0]>1
        r=r.max(pivot(i))
    assert r<p-B('.011') and bounds(j+1)[0]>1
    assert bounds(600)[1]<B('.01') and (B(600)/j)**4*B('.99')>t
    print('PASS head',j,'margin',t.str(10),'first',p.str(9),'rest to 599 <=',r.str(8))
print('PASS large index comparison from 600 by geometric decrease and constant term')
