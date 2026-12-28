"""Independent depth test. Rounded midpoints throughout, no error guarantee.
Run from this directory with a fresh directory argument.
"""
from pathlib import Path
from flint import arb_series as S,ctx
import sys
import Normalized107 as norm
import fold105 as f
def main(out,M=102,L=76,prec=1620,Ns=(720,1150)):
    out.mkdir(parents=True,exist_ok=False)
    print('DIAGNOSTIC midpoint only',M,L,prec,Ns,flush=True)
    original=f.sw.root
    def recalc():
        x,_=original()
        return x,f.sw.rate(x.mid())
    f.sw.root=recalc
    data=norm.setup(M,L,prec)
    R=f.sw.root()[1].mid()
    print('R',R.str(130,radius=False),flush=True)
    for N in Ns:
        ctx.cap=L+3
        y,F=f.evaluate(data,L,N)
        ctx.cap=L+1
        e=S([0,1])
        D=f.pt(F(4*R*e/(1-e)**2))
        assert min(F.prec,D.prec)>=L+1
        results=[(str(j),F[j].mid().str(105,radius=False),D[j].mid().str(105,radius=False))
                 for j in range(1,L+1)]
        (out/('coeff108-'+str(N)+'.txt')).write_text(
            '\n'.join(' '.join(line) for line in results))
        print('length',N,flush=True)
        for j in range(40,L+1,4):
            print(j,float(F[j]),float(D[j]),flush=True)
if __name__=='__main__':main(Path(sys.argv[1]))
