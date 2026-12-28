"""Cross-check scalar gauge, folded sums, full FFT, earlier sign evidence and S_225/S_226.
A run requires the 215 actual checked paths. All conclusions use the physical premises in the paper.
"""
from pathlib import Path
import sys,contextlib,io
import allorders122 as more
from recoverycheck122 import source,check,signed,sample,ctx,B
from project122 import bounds
if not __debug__:raise RuntimeError
def verify(folder):
    with contextlib.redirect_stdout(io.StringIO()):
        x=more.check(folder)
        y,q=source()
    check(y)
    data={i:sample((folder/f'node-{i}.log').read_text(encoding='ascii'),i) for i in range(215)}
    v=dict(signed(data,y,q))
    assert set(v)==set(range(229,247))
    assert set(x)==set(range(4,248))
    assert all(x[n]<0 for n in range(4,230))
    assert all(x[n]>0 for n in range(230,248))
    assert B('-7.84342')<x[229]<B('-7.84341')
    assert B('17.21734')<x[230]<B('17.21735')
    assert B('24.9')<x[247]<B('35.1')
    for n in v:
        assert x[n].overlaps(v[n])
        print('both',n,v[n].str(15),x[n].str(15))
        if n<231:
            m=n-2
            factor=B(m)*(m-1)/(227*226)
            tail=bounds(m)[2]*factor
            sa=x[n]-q[n-229][1]-tail
            lo,hi=('-181.919','-181.918') if n==229 else ('-76.671','-76.670')
            assert B(lo)<sa<B(hi)
            print('S',n-4,sa.str(15),'boundary',(-q[n-229][1]-tail).str(15))
    print('additional order 247',x[247].str(16))
    for n in range(241,247):
        m=n-2
        d=x[n]*227*226/(m*(m-1))-bounds(m)[0]
        assert B('.85')<d<B('1.12')
        print('collar input',n,d.str(13))
    for tag,p in [('negative',lambda z:z<0),('positive',lambda z:z>0),('inconclusive',lambda z:z.contains(0))]:
        spans=[]
        for n in sorted(x):
            if not p(x[n]):continue
            if spans and spans[-1][1]==n-1:spans[-1][1]=n
            else:spans.append([n,n])
        print(tag,spans)
    print('PASS physical phase change and last six bounds under the cited assumptions. From 248 unresolved.')
    return x
if __name__=='__main__':verify(Path(sys.argv[1] if len(sys.argv)>1 else 'circle122'))
