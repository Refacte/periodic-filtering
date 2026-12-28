"""Exact rational endpoint audit with an alternate precision ladder and the same chart construction."""
import sys,contextlib,io
from fractions import Fraction as Q
from pathlib import Path
import station121 as s
if not __debug__:raise ValueError
def check(j,enc):
    data=s.init(j,enc)
    y,T=data[3]
    stack=None
    for n in (150,251,422,745,940,940):
        stack,y,T=s.flow(j,data,y,T,stack,n)
    stack=s.flow(j,data,y,T,stack,940,proof=True)
    section=Path('station121.log').read_text().split('PASS node '+str(j)+' ')[1].split('chart ')[0]
    row=[x.split(' ',3)[1:] for x in section.splitlines() if x.startswith('endpoint ')]
    assert len(row)==(8 if j==224 else 4)
    numbers=dict(zip(('Y','T0','A2450','T2450'),(y,T,*stack[s.J])))
    for key,axis,t in row:
        q=getattr(numbers[key],axis)
        assert q.is_exact()
        v,r=map(Q,t[1:-1].split(' +/- '))
        assert abs(Q(str(q.fmpq()))-v)+Q('1e-840')<r<Q('1e-838')
if __name__=='__main__':
    for j in (list(map(int,sys.argv[1:])) or [0,224,1792]):
        with contextlib.redirect_stdout(io.StringIO()):check(j,s.seed(j))
        print('PASS decimal enclosure on alternate 940 digit path at',j,flush=True)
