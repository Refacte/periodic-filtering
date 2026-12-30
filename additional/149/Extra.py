"""Optional high-precision rerun. Work from the standalone review folder
beside the journal folder. No network, no writes with python -B.
"""
import sys,json
from pathlib import Path
root=Path(__file__).resolve().parent
if root.name=='review':sys.path.insert(0,str(root.parent/'edition'/'Notes'))
else:sys.path.insert(0,str(root.parent/'../article'/'Notes'))
from sparsedual import verify,arb,ball,ctx
from guarantee import guaranteed
if not __debug__:raise RuntimeError("enable assertions")
def run(name):
    if name=='tiny':
        prev=json.loads((root/'tiny.json').read_bytes())
        z=guaranteed([(2,1,-15000)],2,'0.125',20)
        assert all(prev[k]==v for k,v in z.items())
        print('PASS',name,z['iterations'])
        return
    assert name in ('Prefix50','Prefix68','Splice50','Splice68')
    data=json.loads((root/(name+'.json')).read_bytes())
    d=data['inputs']
    v=verify(**d)
    assert v==data['report'] and v['scope']=='half-line' and v['positive']
    old=ctx.prec
    try:
        ctx.prec=d['bits']
        # Does the result intersect the 92-cell corner certificate of Theorem 6?
        err=arb(v['radius']).upper()
        assert abs(ball(v['depth'])-ball('.0006069853614212'))<=err+ball('5.50e-13')
        if name.startswith('Prefix'):assert err<ball('2.32e-6')
        print('PASS',name,v['cells'],v['radius'],v['left'],v['tail'],flush=True)
    finally:ctx.prec=old
if __name__=='__main__':
    if not sys.argv[1:]:print('Supply record stems, e.g. python -B Extra.py Prefix50')
    for x in sys.argv[1:]:run(x)
