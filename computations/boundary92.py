'''Finite-section stress test for Theorem 47. Run python -B boundary92.py.
Requires mpmath. No proof of global minimality or of interval signs here.
Use the independently enclosed leading shift and test the next correction
on the original two optimized costs, at two rates bracketing each estimate.
'''
from tiecheck91 import mp, model, check
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    import moments92 as C

def mid(x):
    return mp.mpf(x.l+x.h)/(2*C.S)

def run(prec,tail,ns):
    mp.dps=prec
    def ratio(lam):
        r,q,_=model(lam)
        l=1/(2*(1+mp.sqrt(r)))
        a=b=0
        for u in (l,l+mp.mpf('.5')):
            w=2/abs((1-r)*(1/lam**2-q)-mp.exp(-lam*u)/lam)
            a+=w*u*(1-u)
            b+=w*((1-u)**2+r*u*u)
        return b/a
    l0=mp.findroot(lambda l: ratio(l)-2,(1,1.3))
    check(abs(l0-mid(C.L))<mp.mpf('1e-40'))
    r,q,op=model(l0)
    _,ref=op(max(ns)+tail//2,0,False,0)
    print('digits',prec,'tail',tail,flush=True)
    print('N mode   (root-lambda0-shift*e)/e^2   minus N*eta*shift^2')
    for free in (False,True):
        h1,t1,_=C.solve(1,free)
        h2,t2,_=C.solve(2,free)
        J=2*mid(h1)*mp.diff(ratio,l0)/(1+r*mid(C.z))
        shift=-mid(t2-t1)/J
        slope=mid(C.eta)*shift**2
        for N in ns:
            e=ref[N-1]-q
            def gap(d):
                lam=l0+shift*e+d*e**2
                rr,_,sol=model(lam)
                p1,p2=[sol(N,k,free,tail,ref)[0] for k in (1,2)]
                return (p2-p1)/(lam*rr**N*e**4)
            d=N*slope
            d-=gap(d)/J
            d-=gap(d)/J
            width=mp.mpf('0.05')
            check(gap(d-width)>0>gap(d+width))
            print(N,'free' if free else 'prescribed',mp.nstr(d,11),mp.nstr(d-N*slope,11),flush=True)
if __name__=='__main__':
    run(90,115,[26,27,34,35,42,43])
    run(108,147,[35,42])
