"""Exercise the bounded averaging reference. CPU time is not a theorem."""
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('enable assertions')
root=Path(__file__).resolve().parent
if root.name=='review':sys.path.insert(0,str(root.parent/'edition'/'Notes'))
else:sys.path.insert(0,str(root.parent/'../article'/'Notes'))
from sparsepath import averaged
from sparsedual import verify,ctx,arb,cells,ball
def run():
    # Two starting conventions. One record with multiple interior constraints.
    ctx.prec=176
    count=0
    for poles,b,n,C in [([(2,1)],0,3,[2]),([(2,1)],1,4,[1,3]),([(4,10),('0.05',1)],0,5,[2,4])]:
        _,p,m,M,theta=cells(poles,b,n,2)
        R=(6*sum(m[:-1])/theta).upper()
        for s in (1,4,12,32):
            x,v=averaged(poles,2,b,n,C,s,bits=144)
            price=verify(poles,2,x,bits=320,steps=161)
            g=arb(price['dual_gap']).upper()
            assert g>=0 and g<4*(n-int(not b))*R/s
            print('b',b,'n',n,'steps',s*s,'gap',g.str(8),'comparison',(4*(n-int(not b))*R/s).str(8),flush=True)
            count+=1
    print('PASS',count,'bounded averaging certificates')
if __name__=='__main__':run()
