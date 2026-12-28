"""Controlled midpoint stress test. Reuses the unedited previous recurrence.
Only the proposal for R is collapsed to its midpoint at setup entry.
Compare with StressFold.log at the same parameters. Not an enclosure.
"""
import fold105 as old
from flint import arb_series as S,arb as B,ctx
from pathlib import Path

def setup(M,L,prec):
    src=Path('fold105.py').read_text()
    src=src[src.index('def setup('):src.index('def poly(')]
    assert src.count('_,R=sw.root()')==1
    ns=vars(old).copy()
    exec(src.replace('_,R=sw.root()','_,R=sw.root(); R=R.mid()'),ns)
    data=ns['setup'](M,L,prec)
    beta=data[3]
    print('beta zero differs from one-half by', (beta[0]-B(1)/2).str(8),flush=True)
    assert abs(beta[0]-B(1)/2)<B(2)**(-prec+60)
    return data
def main():
    M,L,prec=85,60,1300
    print('DIAGNOSTIC normalized jet',2*M+1,'degree',L,'bits',prec,flush=True)
    data=setup(M,L,prec)
    R=old.sw.root()[1].mid()
    for N in (122,220,335,510):
        ctx.cap=L+3
        y,F=old.evaluate(data,L,N)
        e=S([0,1])
        D=old.pt(F(4*R*e/(1-e)**2))
        print('shift',N,'   n    B_n       transformed',flush=True)
        for j in range(35,L+1,5):
            print(j,format(float(F[j]),'.13g'),format(float(D[j]),'.13g'),flush=True)
        print('alternation 3-60',all((-1)**j*F[j]<0 for j in range(3,61)),flush=True)
if __name__=='__main__':main()

