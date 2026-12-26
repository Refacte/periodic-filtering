"""Diagnostic only. Three lengths and a shorter control, common chart.
Run in computations or in the working directory with fold105.py.
Rounding radii are discarded, so no enclosures or growth claims result.
"""
import fold105 as f
from flint import arb_series as S,ctx
def main():
    M,L,prec=85,60,1300
    data=f.setup(M,L,prec)
    R=f.sw.root()[1].mid()
    print('DIAGNOSTIC jet',2*M+1,'degree',L,'bits',prec,flush=True)
    for N in (122,220,335,510):
        ctx.cap=L+3
        y,F=f.evaluate(data,L,N)
        e=S([0,1])
        D=f.pt(F(4*R*e/(1-e)**2))
        print('shift',N,'   n    B_n       transformed',flush=True)
        for j in range(35,L+1,5):
            print(j,format(float(F[j]),'.9g'),format(float(D[j]),'.9g'),flush=True)
        print('alternation 3-50',all((-1)**j*F[j]<0 for j in range(3,51)),flush=True)
if __name__=='__main__':main()
