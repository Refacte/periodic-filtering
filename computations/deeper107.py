"""Exploratory midpoint computation only. Takes several minutes or longer.
No enclosure, zero root tail estimate, or divergence conclusion.
Invoke with output directory as argument. Uses the directory containing
this file for the sources read by fold105.py.
"""
from pathlib import Path
import sys
from flint import arb_series as S, ctx
import fold105 as f

def compute(directory):
    directory.mkdir(parents=True,exist_ok=True)
    M,L,prec=131,85,2150
    data=f.setup(M,L,prec)
    print('DIAGNOSTIC degree',2*M+1,'order',L,'precision',prec,flush=True)
    for N in (337,476):
        ctx.cap=L+3
        y,F=f.evaluate(data,L,N)
        e=S([0,1])
        R=f.sw.root()[1].mid()
        ctx.cap=L+1
        D=f.pt(F(4*R*e/(1-e)**2))
        results=[(str(j),F[j].mid().str(55,radius=False),D[j].mid().str(55,radius=False))
                 for j in range(1,L+1)]
        (directory/('coeff107-'+str(N)+'.txt')).write_text(
            '\n'.join(' '.join(line) for line in results))
        print('length',N,flush=True)
        for j in range(50,L+1,5):
            print(j,float(F[j]),float(D[j]),flush=True)
if __name__=='__main__':compute(Path(sys.argv[1]))

