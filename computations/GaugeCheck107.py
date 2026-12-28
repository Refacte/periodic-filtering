"""Controlled setup comparison using the known exact constant of beta.
Both paths are proposals only. Neither verifies the full coefficient array.
"""
from flint import arb_series as S, ctx, arb as B
import fold105 as f
def compare(M,L,prec):
    ctx.prec=prec
    _,R=f.sw.root()
    n=M+L+6
    x,w,k=f.sw.trial(R,2*n+4)
    m=f.sw.mult(x,w,k)
    def extract(z):
        ctx.cap=2*n+14
        u=S([0,0,1])
        b=f.pt(-f.tail((1+z*u*(2-u)).log(),2)/f.tail(m.log(),2))
        ctx.cap=n
        e=S([0,1])
        return f.pt(S([b[2*i] for i in range(n)])(1-(1+e/z).sqrt()))
    print('jet',2*M+1,'order',L,'bits',prec)
    c=extract(R)
    d=extract(R.mid())
    print('original constant minus 1/2', (c[0]-B(1)/2).str(8))
    print('normalized constant minus 1/2', (d[0]-B(1)/2).str(8))
    assert abs(d[0]-B(1)/2)<B(2)**(-prec+60)
    for j in [1,10,40,L]:
        print('difference at', j,(c[j]-d[j]).str(8))
if __name__=='__main__':
    for t in [(56,40,920),(85,60,1300),(131,85,2150)]:
        compare(*t)

